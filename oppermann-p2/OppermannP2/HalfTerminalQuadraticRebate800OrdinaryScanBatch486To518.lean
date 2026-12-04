import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary486
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary518

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads486To488

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage487

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24240,.truncation 4⟩, ⟨28445,.truncation 2⟩, ⟨31851,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26359,.truncation 3⟩, ⟨30532,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24233,.truncation 4⟩, ⟨28071,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32651,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26084,.truncation 3⟩, ⟨26359,.neighbor⟩, ⟨30157,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24226,.truncation 4⟩, ⟨28071,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33451,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26081,.truncation 3⟩, ⟨26082,.neighbor⟩, ⟨26084,.truncation 3⟩, ⟨26359,.neighbor⟩, ⟨30157,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24219,.truncation 4⟩, ⟨28071,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26077,.truncation 3⟩, ⟨26359,.neighbor⟩, ⟨30157,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage487

namespace Stage488

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24232,.truncation 4⟩, ⟨28443,.truncation 2⟩, ⟨31850,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26355,.truncation 3⟩, ⟨30531,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24224,.truncation 4⟩, ⟨28068,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32650,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26077,.truncation 3⟩, ⟨26078,.neighbor⟩, ⟨26080,.truncation 3⟩, ⟨26355,.neighbor⟩, ⟨30155,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24217,.truncation 4⟩, ⟨28068,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33450,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26077,.truncation 3⟩, ⟨26078,.neighbor⟩, ⟨26080,.truncation 3⟩, ⟨26355,.neighbor⟩, ⟨30155,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24210,.truncation 4⟩, ⟨28068,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26073,.truncation 3⟩, ⟨26074,.neighbor⟩, ⟨26076,.truncation 3⟩, ⟨26355,.neighbor⟩, ⟨30155,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage488

private def plans : List Plan := [⟨Stage487.overrides,Stage487.pieces⟩, ⟨Stage488.overrides,Stage488.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 488 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2087 (ordinaryHeadBands% 2087,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 486 Rebate800OrdinaryBoundary486.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 486<headSlot k) (high : headSlot k≤488) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 487 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 488 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 487=2087 by decide +kernel] at lower
  rw [show firstHeadScore 488=2088 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2087≤k := lower.trans starts
  have beforeEnd : k<2096 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 486 488
    Rebate800OrdinaryBoundary486.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads486To488

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads488To490

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage489

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24210,.truncation 4⟩, ⟨28441,.truncation 2⟩, ⟨31849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26352,.truncation 3⟩, ⟨30530,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24199,.truncation 4⟩, ⟨28065,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26077,.truncation 3⟩, ⟨26352,.neighbor⟩, ⟨30153,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24188,.truncation 4⟩, ⟨28065,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26077,.truncation 3⟩, ⟨26352,.neighbor⟩, ⟨30153,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24177,.truncation 4⟩, ⟨28065,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26072,.truncation 3⟩, ⟨26352,.neighbor⟩, ⟨30153,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage489

namespace Stage490

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24230,.truncation 4⟩, ⟨28439,.truncation 2⟩, ⟨31848,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26349,.truncation 3⟩, ⟨30529,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24223,.truncation 4⟩, ⟨28062,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32648,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26073,.truncation 3⟩, ⟨26074,.neighbor⟩, ⟨26075,.truncation 3⟩, ⟨26349,.neighbor⟩, ⟨30151,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24217,.truncation 4⟩, ⟨28062,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33448,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26073,.truncation 3⟩, ⟨26074,.neighbor⟩, ⟨26075,.truncation 3⟩, ⟨26349,.neighbor⟩, ⟨30151,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24211,.truncation 4⟩, ⟨28062,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26068,.truncation 3⟩, ⟨26349,.neighbor⟩, ⟨30151,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage490

private def plans : List Plan := [⟨Stage489.overrides,Stage489.pieces⟩, ⟨Stage490.overrides,Stage490.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 490 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2089 (ordinaryHeadBands% 2089,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 488 Rebate800OrdinaryScanReads486To488.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 488<headSlot k) (high : headSlot k≤490) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 489 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 490 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 489=2089 by decide +kernel] at lower
  rw [show firstHeadScore 490=2090 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2089≤k := lower.trans starts
  have beforeEnd : k<2098 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 488 490
    Rebate800OrdinaryScanReads486To488.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads488To490

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads490To492

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage491

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24195,.truncation 4⟩, ⟨28437,.truncation 2⟩, ⟨31847,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26346,.truncation 3⟩, ⟨30527,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24183,.truncation 4⟩, ⟨28059,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32647,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26072,.truncation 3⟩, ⟨26346,.neighbor⟩, ⟨30149,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24170,.truncation 4⟩, ⟨28059,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33447,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26072,.truncation 3⟩, ⟨26346,.neighbor⟩, ⟨30149,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24158,.truncation 4⟩, ⟨28059,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26067,.truncation 3⟩, ⟨26346,.neighbor⟩, ⟨30149,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage491

namespace Stage492

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24195,.truncation 4⟩, ⟨28435,.truncation 2⟩, ⟨31846,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26343,.truncation 3⟩, ⟨30526,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24183,.truncation 4⟩, ⟨28056,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32646,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26068,.truncation 3⟩, ⟨26343,.neighbor⟩, ⟨30147,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24172,.truncation 4⟩, ⟨28056,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33446,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26068,.truncation 3⟩, ⟨26343,.neighbor⟩, ⟨30147,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24160,.truncation 4⟩, ⟨28056,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26060,.truncation 3⟩, ⟨26061,.neighbor⟩, ⟨26064,.truncation 3⟩, ⟨26343,.neighbor⟩, ⟨30147,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage492

private def plans : List Plan := [⟨Stage491.overrides,Stage491.pieces⟩, ⟨Stage492.overrides,Stage492.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 492 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2091 (ordinaryHeadBands% 2091,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 490 Rebate800OrdinaryScanReads488To490.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 490<headSlot k) (high : headSlot k≤492) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 491 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 492 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 491=2091 by decide +kernel] at lower
  rw [show firstHeadScore 492=2092 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2091≤k := lower.trans starts
  have beforeEnd : k<2100 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 490 492
    Rebate800OrdinaryScanReads488To490.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads490To492

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads492To494

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage493

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24208,.truncation 4⟩, ⟨28432,.truncation 2⟩, ⟨31845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26340,.truncation 3⟩, ⟨30525,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24200,.truncation 4⟩, ⟨28053,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26067,.truncation 3⟩, ⟨26340,.neighbor⟩, ⟨30145,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24192,.truncation 4⟩, ⟨28053,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26067,.truncation 3⟩, ⟨26340,.neighbor⟩, ⟨30145,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24184,.truncation 4⟩, ⟨28053,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26060,.truncation 3⟩, ⟨26340,.neighbor⟩, ⟨30145,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage493

namespace Stage494

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24180,.truncation 4⟩, ⟨28430,.truncation 2⟩, ⟨31844,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26336,.truncation 3⟩, ⟨30524,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24167,.truncation 4⟩, ⟨28051,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32644,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26064,.truncation 3⟩, ⟨26336,.neighbor⟩, ⟨30144,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24154,.truncation 4⟩, ⟨28051,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33444,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26064,.truncation 3⟩, ⟨26336,.neighbor⟩, ⟨30144,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24141,.truncation 4⟩, ⟨28051,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26053,.truncation 3⟩, ⟨26055,.neighbor⟩, ⟨26056,.truncation 3⟩, ⟨26336,.neighbor⟩, ⟨30144,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage494

private def plans : List Plan := [⟨Stage493.overrides,Stage493.pieces⟩, ⟨Stage494.overrides,Stage494.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 494 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2093 (ordinaryHeadBands% 2093,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 492 Rebate800OrdinaryScanReads490To492.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 492<headSlot k) (high : headSlot k≤494) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 493 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 494 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 493=2093 by decide +kernel] at lower
  rw [show firstHeadScore 494=2094 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2093≤k := lower.trans starts
  have beforeEnd : k<2102 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 492 494
    Rebate800OrdinaryScanReads490To492.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads492To494

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads494To496

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage495

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24204,.truncation 4⟩, ⟨28428,.truncation 2⟩, ⟨31843,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26333,.truncation 3⟩, ⟨30523,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24197,.truncation 4⟩, ⟨28048,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32643,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26060,.truncation 3⟩, ⟨26333,.neighbor⟩, ⟨30141,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24189,.truncation 4⟩, ⟨28048,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33443,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26060,.truncation 3⟩, ⟨26333,.neighbor⟩, ⟨30141,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24182,.truncation 4⟩, ⟨28048,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26049,.truncation 3⟩, ⟨26333,.neighbor⟩, ⟨30141,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage495

namespace Stage496

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24164,.truncation 4⟩, ⟨28426,.truncation 2⟩, ⟨31842,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26330,.truncation 3⟩, ⟨30522,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24149,.truncation 4⟩, ⟨28045,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32642,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26053,.truncation 3⟩, ⟨26055,.neighbor⟩, ⟨26056,.truncation 3⟩, ⟨26330,.neighbor⟩, ⟨30140,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24135,.truncation 4⟩, ⟨28045,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33442,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26053,.truncation 3⟩, ⟨26055,.neighbor⟩, ⟨26056,.truncation 3⟩, ⟨26330,.neighbor⟩, ⟨30140,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24120,.truncation 4⟩, ⟨28045,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26048,.truncation 3⟩, ⟨26330,.neighbor⟩, ⟨30140,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage496

private def plans : List Plan := [⟨Stage495.overrides,Stage495.pieces⟩, ⟨Stage496.overrides,Stage496.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 496 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2095 (ordinaryHeadBands% 2095,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 494 Rebate800OrdinaryScanReads492To494.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 494<headSlot k) (high : headSlot k≤496) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 495 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 496 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 495=2095 by decide +kernel] at lower
  rw [show firstHeadScore 496=2096 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2095≤k := lower.trans starts
  have beforeEnd : k<2104 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 494 496
    Rebate800OrdinaryScanReads492To494.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads494To496

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads496To498

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage497

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24189,.truncation 4⟩, ⟨28424,.truncation 2⟩, ⟨31841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26327,.truncation 3⟩, ⟨30521,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24181,.truncation 4⟩, ⟨28042,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26049,.truncation 3⟩, ⟨26050,.neighbor⟩, ⟨26051,.truncation 3⟩, ⟨26327,.neighbor⟩, ⟨30138,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24172,.truncation 4⟩, ⟨28042,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26049,.truncation 3⟩, ⟨26327,.neighbor⟩, ⟨30138,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24164,.truncation 4⟩, ⟨28042,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26044,.truncation 3⟩, ⟨26327,.neighbor⟩, ⟨30138,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage497

namespace Stage498

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24178,.truncation 4⟩, ⟨28422,.truncation 2⟩, ⟨31840,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26324,.truncation 3⟩, ⟨30520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24168,.truncation 4⟩, ⟨28039,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32640,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26048,.truncation 3⟩, ⟨26324,.neighbor⟩, ⟨30136,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24157,.truncation 4⟩, ⟨28039,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33440,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26048,.truncation 3⟩, ⟨26324,.neighbor⟩, ⟨30136,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24148,.truncation 4⟩, ⟨28039,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26037,.truncation 3⟩, ⟨26038,.neighbor⟩, ⟨26040,.truncation 3⟩, ⟨26043,.neighbor⟩, ⟨26044,.truncation 3⟩, ⟨26324,.neighbor⟩, ⟨30136,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage498

private def plans : List Plan := [⟨Stage497.overrides,Stage497.pieces⟩, ⟨Stage498.overrides,Stage498.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 498 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2097 (ordinaryHeadBands% 2097,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 496 Rebate800OrdinaryScanReads494To496.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 496<headSlot k) (high : headSlot k≤498) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 497 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 498 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 497=2097 by decide +kernel] at lower
  rw [show firstHeadScore 498=2098 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2097≤k := lower.trans starts
  have beforeEnd : k<2106 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 496 498
    Rebate800OrdinaryScanReads494To496.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads496To498

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads498To500

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage499

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24182,.truncation 4⟩, ⟨28420,.truncation 2⟩, ⟨31839,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26321,.truncation 3⟩, ⟨30518,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24174,.truncation 4⟩, ⟨28036,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32639,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26044,.truncation 3⟩, ⟨26321,.neighbor⟩, ⟨30134,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24166,.truncation 4⟩, ⟨28036,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33439,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26044,.truncation 3⟩, ⟨26321,.neighbor⟩, ⟨30134,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24158,.truncation 4⟩, ⟨28036,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26033,.truncation 3⟩, ⟨26034,.neighbor⟩, ⟨26035,.truncation 3⟩, ⟨26321,.neighbor⟩, ⟨30134,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage499

namespace Stage500

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24148,.truncation 4⟩, ⟨28418,.truncation 2⟩, ⟨31838,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26318,.truncation 3⟩, ⟨30517,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24134,.truncation 4⟩, ⟨28033,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32638,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26040,.truncation 3⟩, ⟨26043,.neighbor⟩, ⟨26044,.truncation 3⟩, ⟨26318,.neighbor⟩, ⟨30132,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24120,.truncation 4⟩, ⟨28033,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33438,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26040,.truncation 3⟩, ⟨26043,.neighbor⟩, ⟨26044,.truncation 3⟩, ⟨26318,.neighbor⟩, ⟨30132,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24106,.truncation 4⟩, ⟨28033,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26032,.truncation 3⟩, ⟨26318,.neighbor⟩, ⟨30132,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage500

private def plans : List Plan := [⟨Stage499.overrides,Stage499.pieces⟩, ⟨Stage500.overrides,Stage500.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 500 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2099 (ordinaryHeadBands% 2099,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 498 Rebate800OrdinaryScanReads496To498.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 498<headSlot k) (high : headSlot k≤500) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 499 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 500 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 499=2099 by decide +kernel] at lower
  rw [show firstHeadScore 500=2100 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2099≤k := lower.trans starts
  have beforeEnd : k<2108 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 498 500
    Rebate800OrdinaryScanReads496To498.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads498To500

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads500To502

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage501

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24170,.truncation 4⟩, ⟨28415,.truncation 2⟩, ⟨31837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26315,.truncation 3⟩, ⟨30516,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24160,.truncation 4⟩, ⟨28030,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26036,.truncation 3⟩, ⟨26315,.neighbor⟩, ⟨30130,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24151,.truncation 4⟩, ⟨28030,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26036,.truncation 3⟩, ⟨26315,.neighbor⟩, ⟨30130,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24142,.truncation 4⟩, ⟨28030,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26028,.truncation 3⟩, ⟨26315,.neighbor⟩, ⟨30130,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage501

namespace Stage502

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24176,.truncation 4⟩, ⟨28413,.truncation 2⟩, ⟨31836,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26311,.truncation 3⟩, ⟨30515,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24168,.truncation 4⟩, ⟨28027,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32636,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26032,.truncation 3⟩, ⟨26311,.neighbor⟩, ⟨30128,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24161,.truncation 4⟩, ⟨28027,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33436,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26032,.truncation 3⟩, ⟨26311,.neighbor⟩, ⟨30128,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24154,.truncation 4⟩, ⟨28027,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26022,.truncation 3⟩, ⟨26023,.neighbor⟩, ⟨26024,.truncation 3⟩, ⟨26311,.neighbor⟩, ⟨30128,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage502

private def plans : List Plan := [⟨Stage501.overrides,Stage501.pieces⟩, ⟨Stage502.overrides,Stage502.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 502 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2101 (ordinaryHeadBands% 2101,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 500 Rebate800OrdinaryScanReads498To500.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 500<headSlot k) (high : headSlot k≤502) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 501 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 502 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 501=2101 by decide +kernel] at lower
  rw [show firstHeadScore 502=2102 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2101≤k := lower.trans starts
  have beforeEnd : k<2110 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 500 502
    Rebate800OrdinaryScanReads498To500.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads500To502

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads502To504

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage503

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24133,.truncation 4⟩, ⟨28411,.truncation 2⟩, ⟨31835,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26308,.truncation 3⟩, ⟨30514,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24118,.truncation 4⟩, ⟨28024,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32635,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26028,.truncation 3⟩, ⟨26029,.neighbor⟩, ⟨26030,.truncation 3⟩, ⟨26308,.neighbor⟩, ⟨30126,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24103,.truncation 4⟩, ⟨28024,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33435,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26028,.truncation 3⟩, ⟨26029,.neighbor⟩, ⟨26030,.truncation 3⟩, ⟨26308,.neighbor⟩, ⟨30126,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24088,.truncation 4⟩, ⟨28024,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26020,.truncation 3⟩, ⟨26308,.neighbor⟩, ⟨30126,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage503

namespace Stage504

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24113,.truncation 4⟩, ⟨28409,.truncation 2⟩, ⟨31834,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26305,.truncation 3⟩, ⟨30513,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24095,.truncation 4⟩, ⟨28021,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32634,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26027,.truncation 3⟩, ⟨26305,.neighbor⟩, ⟨30125,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24076,.truncation 4⟩, ⟨28021,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33434,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26025,.truncation 3⟩, ⟨26305,.neighbor⟩, ⟨30125,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24059,.truncation 4⟩, ⟨28021,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26019,.truncation 3⟩, ⟨26305,.neighbor⟩, ⟨30125,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage504

private def plans : List Plan := [⟨Stage503.overrides,Stage503.pieces⟩, ⟨Stage504.overrides,Stage504.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 504 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2103 (ordinaryHeadBands% 2103,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 502 Rebate800OrdinaryScanReads500To502.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 502<headSlot k) (high : headSlot k≤504) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 503 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 504 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 503=2103 by decide +kernel] at lower
  rw [show firstHeadScore 504=2104 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2103≤k := lower.trans starts
  have beforeEnd : k<2112 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 502 504
    Rebate800OrdinaryScanReads500To502.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads502To504

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads504To506

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage505

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24166,.truncation 4⟩, ⟨28407,.truncation 2⟩, ⟨31833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26302,.truncation 3⟩, ⟨30512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24160,.truncation 4⟩, ⟨28019,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26020,.truncation 3⟩, ⟨26302,.neighbor⟩, ⟨30122,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24153,.truncation 4⟩, ⟨28019,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26020,.truncation 3⟩, ⟨26302,.neighbor⟩, ⟨30122,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24146,.truncation 4⟩, ⟨28019,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26013,.truncation 3⟩, ⟨26014,.neighbor⟩, ⟨26015,.truncation 3⟩, ⟨26302,.neighbor⟩, ⟨30122,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage505

namespace Stage506

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24155,.truncation 4⟩, ⟨28405,.truncation 2⟩, ⟨31832,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26299,.truncation 3⟩, ⟨30510,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24146,.truncation 4⟩, ⟨28015,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32632,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26017,.truncation 3⟩, ⟨26018,.neighbor⟩, ⟨26019,.truncation 3⟩, ⟨26299,.neighbor⟩, ⟨30120,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24138,.truncation 4⟩, ⟨28015,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33432,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26017,.truncation 3⟩, ⟨26018,.neighbor⟩, ⟨26019,.truncation 3⟩, ⟨26299,.neighbor⟩, ⟨30120,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24130,.truncation 4⟩, ⟨28015,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26013,.truncation 3⟩, ⟨26299,.neighbor⟩, ⟨30120,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage506

private def plans : List Plan := [⟨Stage505.overrides,Stage505.pieces⟩, ⟨Stage506.overrides,Stage506.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 506 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2105 (ordinaryHeadBands% 2105,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 504 Rebate800OrdinaryScanReads502To504.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 504<headSlot k) (high : headSlot k≤506) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 505 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 506 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 505=2105 by decide +kernel] at lower
  rw [show firstHeadScore 506=2106 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2105≤k := lower.trans starts
  have beforeEnd : k<2114 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 504 506
    Rebate800OrdinaryScanReads502To504.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads504To506

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads506To508

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage507

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24159,.truncation 4⟩, ⟨28402,.truncation 2⟩, ⟨31831,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26296,.truncation 3⟩, ⟨30509,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24152,.truncation 4⟩, ⟨28012,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32631,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26013,.truncation 3⟩, ⟨26014,.neighbor⟩, ⟨26015,.truncation 3⟩, ⟨26296,.neighbor⟩, ⟨30118,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24146,.truncation 4⟩, ⟨28012,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33431,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26013,.truncation 3⟩, ⟨26014,.neighbor⟩, ⟨26015,.truncation 3⟩, ⟨26296,.neighbor⟩, ⟨30118,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24139,.truncation 4⟩, ⟨28012,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26005,.truncation 3⟩, ⟨26006,.neighbor⟩, ⟨26008,.truncation 3⟩, ⟨26296,.neighbor⟩, ⟨30118,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage507

namespace Stage508

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24127,.truncation 4⟩, ⟨28400,.truncation 2⟩, ⟨31830,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26292,.truncation 3⟩, ⟨30508,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24115,.truncation 4⟩, ⟨28009,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32630,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26013,.truncation 3⟩, ⟨26292,.neighbor⟩, ⟨30116,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24104,.truncation 4⟩, ⟨28009,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33430,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26013,.truncation 3⟩, ⟨26292,.neighbor⟩, ⟨30116,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24092,.truncation 4⟩, ⟨28009,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26001,.truncation 3⟩, ⟨26002,.neighbor⟩, ⟨26005,.truncation 3⟩, ⟨26292,.neighbor⟩, ⟨30116,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage508

private def plans : List Plan := [⟨Stage507.overrides,Stage507.pieces⟩, ⟨Stage508.overrides,Stage508.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 508 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2107 (ordinaryHeadBands% 2107,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 506 Rebate800OrdinaryScanReads504To506.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 506<headSlot k) (high : headSlot k≤508) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 507 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 508 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 507=2107 by decide +kernel] at lower
  rw [show firstHeadScore 508=2108 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2107≤k := lower.trans starts
  have beforeEnd : k<2116 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 506 508
    Rebate800OrdinaryScanReads504To506.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads506To508

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads508To510

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage509

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24130,.truncation 4⟩, ⟨28398,.truncation 2⟩, ⟨31829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26289,.truncation 3⟩, ⟨30507,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24120,.truncation 4⟩, ⟨28006,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26008,.truncation 3⟩, ⟨26289,.neighbor⟩, ⟨30114,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24110,.truncation 4⟩, ⟨28006,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26008,.truncation 3⟩, ⟨26289,.neighbor⟩, ⟨30114,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24099,.truncation 4⟩, ⟨28006,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26000,.truncation 3⟩, ⟨26289,.neighbor⟩, ⟨30114,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage509

namespace Stage510

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24121,.truncation 4⟩, ⟨28396,.truncation 2⟩, ⟨31828,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26286,.truncation 3⟩, ⟨30506,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24110,.truncation 4⟩, ⟨28003,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32628,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26001,.truncation 3⟩, ⟨26002,.neighbor⟩, ⟨26005,.truncation 3⟩, ⟨26006,.neighbor⟩, ⟨26008,.truncation 3⟩, ⟨26286,.neighbor⟩, ⟨30113,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24099,.truncation 4⟩, ⟨28003,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33428,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26001,.truncation 3⟩, ⟨26002,.neighbor⟩, ⟨26005,.truncation 3⟩, ⟨26006,.neighbor⟩, ⟨26007,.truncation 3⟩, ⟨26286,.neighbor⟩, ⟨30113,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24088,.truncation 4⟩, ⟨28003,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25993,.truncation 3⟩, ⟨25994,.neighbor⟩, ⟨25997,.truncation 3⟩, ⟨26286,.neighbor⟩, ⟨30113,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage510

private def plans : List Plan := [⟨Stage509.overrides,Stage509.pieces⟩, ⟨Stage510.overrides,Stage510.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 510 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2109 (ordinaryHeadBands% 2109,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 508 Rebate800OrdinaryScanReads506To508.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 508<headSlot k) (high : headSlot k≤510) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 509 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 510 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 509=2109 by decide +kernel] at lower
  rw [show firstHeadScore 510=2110 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2109≤k := lower.trans starts
  have beforeEnd : k<2118 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 508 510
    Rebate800OrdinaryScanReads506To508.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads508To510

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads510To512

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage511

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24120,.truncation 4⟩, ⟨28394,.truncation 2⟩, ⟨31827,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26283,.truncation 3⟩, ⟨30505,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24109,.truncation 4⟩, ⟨28001,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32627,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26001,.truncation 3⟩, ⟨26283,.neighbor⟩, ⟨30111,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24099,.truncation 4⟩, ⟨28001,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33427,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26001,.truncation 3⟩, ⟨26283,.neighbor⟩, ⟨30111,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24088,.truncation 4⟩, ⟨28001,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25993,.truncation 3⟩, ⟨25995,.neighbor⟩, ⟨25996,.truncation 3⟩, ⟨26283,.neighbor⟩, ⟨30111,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage511

namespace Stage512

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24137,.truncation 4⟩, ⟨28392,.truncation 2⟩, ⟨31826,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26280,.truncation 3⟩, ⟨30503,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24131,.truncation 4⟩, ⟨27998,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32626,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25993,.truncation 3⟩, ⟨25994,.neighbor⟩, ⟨25997,.truncation 3⟩, ⟨26280,.neighbor⟩, ⟨30108,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24124,.truncation 4⟩, ⟨27998,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33426,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25993,.truncation 3⟩, ⟨25994,.neighbor⟩, ⟨25997,.truncation 3⟩, ⟨26280,.neighbor⟩, ⟨30108,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24118,.truncation 4⟩, ⟨27998,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25987,.truncation 3⟩, ⟨25988,.neighbor⟩, ⟨25989,.truncation 3⟩, ⟨26280,.neighbor⟩, ⟨30108,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage512

private def plans : List Plan := [⟨Stage511.overrides,Stage511.pieces⟩, ⟨Stage512.overrides,Stage512.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 512 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2111 (ordinaryHeadBands% 2111,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 510 Rebate800OrdinaryScanReads508To510.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 510<headSlot k) (high : headSlot k≤512) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 511 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 512 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 511=2111 by decide +kernel] at lower
  rw [show firstHeadScore 512=2112 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2111≤k := lower.trans starts
  have beforeEnd : k<2120 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 510 512
    Rebate800OrdinaryScanReads508To510.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads510To512

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads512To514

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage513

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24128,.truncation 4⟩, ⟨28389,.truncation 2⟩, ⟨31825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26277,.truncation 3⟩, ⟨30502,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24121,.truncation 4⟩, ⟨27994,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25993,.truncation 3⟩, ⟨26277,.neighbor⟩, ⟨30106,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24113,.truncation 4⟩, ⟨27994,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25992,.truncation 3⟩, ⟨26277,.neighbor⟩, ⟨30106,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24106,.truncation 4⟩, ⟨27994,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25985,.truncation 3⟩, ⟨26277,.neighbor⟩, ⟨30106,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage513

namespace Stage514

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24109,.truncation 4⟩, ⟨28387,.truncation 2⟩, ⟨31824,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26273,.truncation 3⟩, ⟨30501,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24099,.truncation 4⟩, ⟨27991,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32624,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25989,.truncation 3⟩, ⟨26273,.neighbor⟩, ⟨30104,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24088,.truncation 4⟩, ⟨27991,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33424,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25989,.truncation 3⟩, ⟨26273,.neighbor⟩, ⟨30104,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24078,.truncation 4⟩, ⟨27991,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25981,.truncation 3⟩, ⟨25982,.neighbor⟩, ⟨25983,.truncation 3⟩, ⟨26273,.neighbor⟩, ⟨30104,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage514

private def plans : List Plan := [⟨Stage513.overrides,Stage513.pieces⟩, ⟨Stage514.overrides,Stage514.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 514 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2113 (ordinaryHeadBands% 2113,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 512 Rebate800OrdinaryScanReads510To512.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 512<headSlot k) (high : headSlot k≤514) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 513 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 514 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 513=2113 by decide +kernel] at lower
  rw [show firstHeadScore 514=2114 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2113≤k := lower.trans starts
  have beforeEnd : k<2122 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 512 514
    Rebate800OrdinaryScanReads510To512.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads512To514

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads514To516

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage515

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24100,.truncation 4⟩, ⟨28385,.truncation 2⟩, ⟨31823,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26270,.truncation 3⟩, ⟨30500,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24088,.truncation 4⟩, ⟨27988,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32623,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25985,.truncation 3⟩, ⟨25986,.neighbor⟩, ⟨25987,.truncation 3⟩, ⟨26270,.neighbor⟩, ⟨30102,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24077,.truncation 4⟩, ⟨27988,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33423,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25985,.truncation 3⟩, ⟨25986,.neighbor⟩, ⟨25987,.truncation 3⟩, ⟨26270,.neighbor⟩, ⟨30102,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24066,.truncation 4⟩, ⟨27988,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25981,.truncation 3⟩, ⟨26270,.neighbor⟩, ⟨30102,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage515

namespace Stage516

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24111,.truncation 4⟩, ⟨28383,.truncation 2⟩, ⟨31822,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26267,.truncation 3⟩, ⟨30499,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24103,.truncation 4⟩, ⟨27985,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32622,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25983,.truncation 3⟩, ⟨26267,.neighbor⟩, ⟨30100,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24095,.truncation 4⟩, ⟨27985,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33422,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25983,.truncation 3⟩, ⟨26267,.neighbor⟩, ⟨30100,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24087,.truncation 4⟩, ⟨27985,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25977,.truncation 3⟩, ⟨26267,.neighbor⟩, ⟨30100,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage516

private def plans : List Plan := [⟨Stage515.overrides,Stage515.pieces⟩, ⟨Stage516.overrides,Stage516.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 516 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2115 (ordinaryHeadBands% 2115,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 514 Rebate800OrdinaryScanReads512To514.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 514<headSlot k) (high : headSlot k≤516) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 515 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 516 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 515=2115 by decide +kernel] at lower
  rw [show firstHeadScore 516=2116 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2115≤k := lower.trans starts
  have beforeEnd : k<2124 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 514 516
    Rebate800OrdinaryScanReads512To514.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads514To516

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads516To518

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage517

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24107,.truncation 4⟩, ⟨28381,.truncation 2⟩, ⟨31821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26264,.truncation 3⟩, ⟨30498,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24098,.truncation 4⟩, ⟨27982,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25981,.truncation 3⟩, ⟨26264,.neighbor⟩, ⟨30098,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24090,.truncation 4⟩, ⟨27982,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25981,.truncation 3⟩, ⟨26264,.neighbor⟩, ⟨30098,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24081,.truncation 4⟩, ⟨27982,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25969,.truncation 3⟩, ⟨25970,.neighbor⟩, ⟨25973,.truncation 3⟩, ⟨25974,.neighbor⟩, ⟨25975,.truncation 3⟩, ⟨26264,.neighbor⟩, ⟨30098,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage517

namespace Stage518

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24107,.truncation 4⟩, ⟨28379,.truncation 2⟩, ⟨31820,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26261,.truncation 3⟩, ⟨30496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24099,.truncation 4⟩, ⟨27979,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32620,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25976,.truncation 3⟩, ⟨26261,.neighbor⟩, ⟨30096,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24092,.truncation 4⟩, ⟨27979,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33420,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25976,.truncation 3⟩, ⟨26261,.neighbor⟩, ⟨30096,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24084,.truncation 4⟩, ⟨27979,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25965,.truncation 3⟩, ⟨25966,.neighbor⟩, ⟨25967,.truncation 3⟩, ⟨26261,.neighbor⟩, ⟨30096,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage518

private def plans : List Plan := [⟨Stage517.overrides,Stage517.pieces⟩, ⟨Stage518.overrides,Stage518.pieces⟩]

def packed := Rebate800OrdinaryBoundary518.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2117 (ordinaryHeadBands% 2117,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 516 Rebate800OrdinaryScanReads514To516.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 516<headSlot k) (high : headSlot k≤518) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 517 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 518 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 517=2117 by decide +kernel] at lower
  rw [show firstHeadScore 518=2118 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2117≤k := lower.trans starts
  have beforeEnd : k<2126 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 516 518
    Rebate800OrdinaryScanReads514To516.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads516To518

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch486To518

theorem certified : Rebate800StageReads.CertifiedBlock 25000 486 518 Rebate800OrdinaryBoundary486.packed Rebate800OrdinaryBoundary518.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads486To488.block).append Rebate800OrdinaryScanReads488To490.block).append Rebate800OrdinaryScanReads490To492.block).append Rebate800OrdinaryScanReads492To494.block).append Rebate800OrdinaryScanReads494To496.block).append Rebate800OrdinaryScanReads496To498.block).append Rebate800OrdinaryScanReads498To500.block).append Rebate800OrdinaryScanReads500To502.block).append Rebate800OrdinaryScanReads502To504.block).append Rebate800OrdinaryScanReads504To506.block).append Rebate800OrdinaryScanReads506To508.block).append Rebate800OrdinaryScanReads508To510.block).append Rebate800OrdinaryScanReads510To512.block).append Rebate800OrdinaryScanReads512To514.block).append Rebate800OrdinaryScanReads514To516.block).append Rebate800OrdinaryScanReads516To518.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch486To518
