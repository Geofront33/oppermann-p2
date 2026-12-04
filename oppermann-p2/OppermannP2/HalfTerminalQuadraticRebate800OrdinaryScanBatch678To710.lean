import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary678
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary710

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads678To680

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage679

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23397,.truncation 4⟩, ⟨28000,.truncation 2⟩, ⟨31659,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25722,.truncation 3⟩, ⟨30180,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23387,.truncation 4⟩, ⟨27503,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32459,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25416,.truncation 3⟩, ⟨25722,.neighbor⟩, ⟨29781,.truncation 1⟩, ⟨30180,.neighbor⟩, ⟨30279,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23377,.truncation 4⟩, ⟨27503,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33259,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25416,.truncation 3⟩, ⟨25722,.neighbor⟩, ⟨29781,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23368,.truncation 4⟩, ⟨27503,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25393,.truncation 3⟩, ⟨25394,.neighbor⟩, ⟨25396,.truncation 3⟩, ⟨25397,.neighbor⟩, ⟨25398,.truncation 3⟩, ⟨25722,.neighbor⟩, ⟨29781,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage679

namespace Stage680

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23404,.truncation 4⟩, ⟨27998,.truncation 2⟩, ⟨31658,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25718,.truncation 3⟩, ⟨30178,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23396,.truncation 4⟩, ⟨27500,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32458,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25411,.truncation 3⟩, ⟨25718,.neighbor⟩, ⟨29779,.truncation 1⟩, ⟨30178,.neighbor⟩, ⟨30277,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23389,.truncation 4⟩, ⟨27500,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33258,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25410,.truncation 3⟩, ⟨25718,.neighbor⟩, ⟨29779,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23382,.truncation 4⟩, ⟨27500,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25392,.truncation 3⟩, ⟨25718,.neighbor⟩, ⟨29779,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage680

private def plans : List Plan := [⟨Stage679.overrides,Stage679.pieces⟩, ⟨Stage680.overrides,Stage680.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 680 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2279 (ordinaryHeadBands% 2279,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 678 Rebate800OrdinaryBoundary678.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 678<headSlot k) (high : headSlot k≤680) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 679 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 680 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 679=2279 by decide +kernel] at lower
  rw [show firstHeadScore 680=2280 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2279≤k := lower.trans starts
  have beforeEnd : k<2288 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 678 680
    Rebate800OrdinaryBoundary678.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads678To680

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads680To682

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage681

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23391,.truncation 4⟩, ⟨27995,.truncation 2⟩, ⟨31657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25714,.truncation 3⟩, ⟨30176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23381,.truncation 4⟩, ⟨27497,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25404,.truncation 3⟩, ⟨25405,.neighbor⟩, ⟨25407,.truncation 3⟩, ⟨25714,.neighbor⟩, ⟨29777,.truncation 1⟩, ⟨30176,.neighbor⟩, ⟨30276,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23372,.truncation 4⟩, ⟨27497,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25404,.truncation 3⟩, ⟨25714,.neighbor⟩, ⟨29777,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23363,.truncation 4⟩, ⟨27497,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25387,.truncation 3⟩, ⟨25390,.neighbor⟩, ⟨25392,.truncation 3⟩, ⟨25714,.neighbor⟩, ⟨29777,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage681

namespace Stage682

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23378,.truncation 4⟩, ⟨27993,.truncation 2⟩, ⟨31656,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25711,.truncation 3⟩, ⟨30174,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23367,.truncation 4⟩, ⟨27494,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32456,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25399,.truncation 3⟩, ⟨25400,.neighbor⟩, ⟨25402,.truncation 3⟩, ⟨25711,.neighbor⟩, ⟨29775,.truncation 1⟩, ⟨30174,.neighbor⟩, ⟨30274,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23357,.truncation 4⟩, ⟨27494,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33256,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25399,.truncation 3⟩, ⟨25400,.neighbor⟩, ⟨25402,.truncation 3⟩, ⟨25711,.neighbor⟩, ⟨29775,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23346,.truncation 4⟩, ⟨27494,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25387,.truncation 3⟩, ⟨25391,.neighbor⟩, ⟨25392,.truncation 3⟩, ⟨25711,.neighbor⟩, ⟨29775,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage682

private def plans : List Plan := [⟨Stage681.overrides,Stage681.pieces⟩, ⟨Stage682.overrides,Stage682.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 682 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2281 (ordinaryHeadBands% 2281,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 680 Rebate800OrdinaryScanReads678To680.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 680<headSlot k) (high : headSlot k≤682) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 681 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 682 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 681=2281 by decide +kernel] at lower
  rw [show firstHeadScore 682=2282 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2281≤k := lower.trans starts
  have beforeEnd : k<2290 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 680 682
    Rebate800OrdinaryScanReads678To680.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads680To682

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads682To684

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage683

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23362,.truncation 4⟩, ⟨27991,.truncation 2⟩, ⟨31655,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25708,.truncation 3⟩, ⟨30172,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23349,.truncation 4⟩, ⟨27491,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32455,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25399,.truncation 3⟩, ⟨25400,.neighbor⟩, ⟨25402,.truncation 3⟩, ⟨25708,.neighbor⟩, ⟨29773,.truncation 1⟩, ⟨30172,.neighbor⟩, ⟨30273,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23336,.truncation 4⟩, ⟨27491,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33255,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25399,.truncation 3⟩, ⟨25400,.neighbor⟩, ⟨25402,.truncation 3⟩, ⟨25708,.neighbor⟩, ⟨29773,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23323,.truncation 4⟩, ⟨27491,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25384,.truncation 3⟩, ⟨25708,.neighbor⟩, ⟨29773,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage683

namespace Stage684

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23384,.truncation 4⟩, ⟨27989,.truncation 2⟩, ⟨31654,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25705,.truncation 3⟩, ⟨30170,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23376,.truncation 4⟩, ⟨27488,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32454,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25393,.truncation 3⟩, ⟨25394,.neighbor⟩, ⟨25396,.truncation 3⟩, ⟨25705,.neighbor⟩, ⟨29771,.truncation 1⟩, ⟨30170,.neighbor⟩, ⟨30272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23368,.truncation 4⟩, ⟨27488,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33254,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25393,.truncation 3⟩, ⟨25394,.neighbor⟩, ⟨25396,.truncation 3⟩, ⟨25705,.neighbor⟩, ⟨29771,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23361,.truncation 4⟩, ⟨27488,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25380,.truncation 3⟩, ⟨25705,.neighbor⟩, ⟨29771,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage684

private def plans : List Plan := [⟨Stage683.overrides,Stage683.pieces⟩, ⟨Stage684.overrides,Stage684.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 684 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2283 (ordinaryHeadBands% 2283,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 682 Rebate800OrdinaryScanReads680To682.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 682<headSlot k) (high : headSlot k≤684) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 683 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 684 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 683=2283 by decide +kernel] at lower
  rw [show firstHeadScore 684=2284 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2283≤k := lower.trans starts
  have beforeEnd : k<2292 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 682 684
    Rebate800OrdinaryScanReads680To682.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads682To684

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads684To686

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage685

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23353,.truncation 4⟩, ⟨27986,.truncation 2⟩, ⟨31653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25701,.truncation 3⟩, ⟨30168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23340,.truncation 4⟩, ⟨27485,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25393,.truncation 3⟩, ⟨25395,.neighbor⟩, ⟨25396,.truncation 3⟩, ⟨25701,.neighbor⟩, ⟨29770,.truncation 1⟩, ⟨30168,.neighbor⟩, ⟨30271,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23327,.truncation 4⟩, ⟨27485,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25392,.truncation 3⟩, ⟨25701,.neighbor⟩, ⟨29770,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23315,.truncation 4⟩, ⟨27485,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25377,.truncation 3⟩, ⟨25378,.neighbor⟩, ⟨25380,.truncation 3⟩, ⟨25701,.neighbor⟩, ⟨29770,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage685

namespace Stage686

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23356,.truncation 4⟩, ⟨27984,.truncation 2⟩, ⟨31652,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25698,.truncation 3⟩, ⟨30166,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23344,.truncation 4⟩, ⟨27483,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32452,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25392,.truncation 3⟩, ⟨25698,.neighbor⟩, ⟨29768,.truncation 1⟩, ⟨30166,.neighbor⟩, ⟨30270,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23332,.truncation 4⟩, ⟨27483,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33252,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25388,.truncation 3⟩, ⟨25390,.neighbor⟩, ⟨25392,.truncation 3⟩, ⟨25698,.neighbor⟩, ⟨29768,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23321,.truncation 4⟩, ⟨27483,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25377,.truncation 3⟩, ⟨25378,.neighbor⟩, ⟨25379,.truncation 3⟩, ⟨25698,.neighbor⟩, ⟨29768,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage686

private def plans : List Plan := [⟨Stage685.overrides,Stage685.pieces⟩, ⟨Stage686.overrides,Stage686.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 686 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2285 (ordinaryHeadBands% 2285,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 684 Rebate800OrdinaryScanReads682To684.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 684<headSlot k) (high : headSlot k≤686) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 685 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 686 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 685=2285 by decide +kernel] at lower
  rw [show firstHeadScore 686=2286 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2285≤k := lower.trans starts
  have beforeEnd : k<2294 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 684 686
    Rebate800OrdinaryScanReads682To684.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads684To686

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads686To688

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage687

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23369,.truncation 4⟩, ⟨27982,.truncation 2⟩, ⟨31651,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25695,.truncation 3⟩, ⟨30164,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23361,.truncation 4⟩, ⟨27480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32451,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25387,.truncation 3⟩, ⟨25391,.neighbor⟩, ⟨25392,.truncation 3⟩, ⟨25695,.neighbor⟩, ⟨29766,.truncation 1⟩, ⟨30164,.neighbor⟩, ⟨30268,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23353,.truncation 4⟩, ⟨27480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33251,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25387,.truncation 3⟩, ⟨25391,.neighbor⟩, ⟨25392,.truncation 3⟩, ⟨25695,.neighbor⟩, ⟨29766,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23345,.truncation 4⟩, ⟨27480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25374,.truncation 3⟩, ⟨25695,.neighbor⟩, ⟨29766,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage687

namespace Stage688

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23361,.truncation 4⟩, ⟨27980,.truncation 2⟩, ⟨31650,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25692,.truncation 3⟩, ⟨30162,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23352,.truncation 4⟩, ⟨27477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32450,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25384,.truncation 3⟩, ⟨25692,.neighbor⟩, ⟨29764,.truncation 1⟩, ⟨30162,.neighbor⟩, ⟨30267,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23343,.truncation 4⟩, ⟨27477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33250,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25384,.truncation 3⟩, ⟨25692,.neighbor⟩, ⟨29764,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23334,.truncation 4⟩, ⟨27477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25370,.truncation 3⟩, ⟨25692,.neighbor⟩, ⟨29764,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage688

private def plans : List Plan := [⟨Stage687.overrides,Stage687.pieces⟩, ⟨Stage688.overrides,Stage688.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 688 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2287 (ordinaryHeadBands% 2287,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 686 Rebate800OrdinaryScanReads684To686.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 686<headSlot k) (high : headSlot k≤688) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 687 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 688 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 687=2287 by decide +kernel] at lower
  rw [show firstHeadScore 688=2288 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2287≤k := lower.trans starts
  have beforeEnd : k<2296 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 686 688
    Rebate800OrdinaryScanReads684To686.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads686To688

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads688To690

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage689

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23358,.truncation 4⟩, ⟨27977,.truncation 2⟩, ⟨31649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25688,.truncation 3⟩, ⟨30160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23349,.truncation 4⟩, ⟨27474,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25380,.truncation 3⟩, ⟨25381,.neighbor⟩, ⟨25382,.truncation 3⟩, ⟨25688,.neighbor⟩, ⟨29762,.truncation 1⟩, ⟨30160,.neighbor⟩, ⟨30265,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23341,.truncation 4⟩, ⟨27474,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25380,.truncation 3⟩, ⟨25688,.neighbor⟩, ⟨29762,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23332,.truncation 4⟩, ⟨27474,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25367,.truncation 3⟩, ⟨25369,.neighbor⟩, ⟨25370,.truncation 3⟩, ⟨25688,.neighbor⟩, ⟨29762,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage689

namespace Stage690

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23349,.truncation 4⟩, ⟨27975,.truncation 2⟩, ⟨31648,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25685,.truncation 3⟩, ⟨30158,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23339,.truncation 4⟩, ⟨27471,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32448,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25377,.truncation 3⟩, ⟨25378,.neighbor⟩, ⟨25380,.truncation 3⟩, ⟨25685,.neighbor⟩, ⟨29760,.truncation 1⟩, ⟨30158,.neighbor⟩, ⟨30264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23330,.truncation 4⟩, ⟨27471,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33248,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25377,.truncation 3⟩, ⟨25378,.neighbor⟩, ⟨25380,.truncation 3⟩, ⟨25685,.neighbor⟩, ⟨29760,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23320,.truncation 4⟩, ⟨27471,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25365,.truncation 3⟩, ⟨25685,.neighbor⟩, ⟨29760,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage690

private def plans : List Plan := [⟨Stage689.overrides,Stage689.pieces⟩, ⟨Stage690.overrides,Stage690.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 690 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2289 (ordinaryHeadBands% 2289,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 688 Rebate800OrdinaryScanReads686To688.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 688<headSlot k) (high : headSlot k≤690) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 689 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 690 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 689=2289 by decide +kernel] at lower
  rw [show firstHeadScore 690=2290 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2289≤k := lower.trans starts
  have beforeEnd : k<2298 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 688 690
    Rebate800OrdinaryScanReads686To688.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads688To690

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads690To692

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage691

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23343,.truncation 4⟩, ⟨27972,.truncation 2⟩, ⟨31647,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25682,.truncation 3⟩, ⟨30156,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23332,.truncation 4⟩, ⟨27468,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32447,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25377,.truncation 3⟩, ⟨25378,.neighbor⟩, ⟨25379,.truncation 3⟩, ⟨25682,.neighbor⟩, ⟨29758,.truncation 1⟩, ⟨30156,.neighbor⟩, ⟨30263,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23322,.truncation 4⟩, ⟨27468,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33247,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25376,.truncation 3⟩, ⟨25682,.neighbor⟩, ⟨29758,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23312,.truncation 4⟩, ⟨27468,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34047,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25360,.truncation 3⟩, ⟨25362,.neighbor⟩, ⟨25363,.truncation 3⟩, ⟨25682,.neighbor⟩, ⟨29758,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage691

namespace Stage692

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23348,.truncation 4⟩, ⟨27970,.truncation 2⟩, ⟨31646,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25678,.truncation 3⟩, ⟨30154,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23339,.truncation 4⟩, ⟨27465,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32446,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25374,.truncation 3⟩, ⟨25678,.neighbor⟩, ⟨29756,.truncation 1⟩, ⟨30154,.neighbor⟩, ⟨30261,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23331,.truncation 4⟩, ⟨27465,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33246,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25374,.truncation 3⟩, ⟨25678,.neighbor⟩, ⟨29756,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23323,.truncation 4⟩, ⟨27465,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34046,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25355,.truncation 3⟩, ⟨25358,.neighbor⟩, ⟨25359,.truncation 3⟩, ⟨25678,.neighbor⟩, ⟨29756,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage692

private def plans : List Plan := [⟨Stage691.overrides,Stage691.pieces⟩, ⟨Stage692.overrides,Stage692.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 692 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2291 (ordinaryHeadBands% 2291,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 690 Rebate800OrdinaryScanReads688To690.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 690<headSlot k) (high : headSlot k≤692) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 691 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 692 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 691=2291 by decide +kernel] at lower
  rw [show firstHeadScore 692=2292 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2291≤k := lower.trans starts
  have beforeEnd : k<2300 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 690 692
    Rebate800OrdinaryScanReads688To690.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads690To692

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads692To694

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage693

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23343,.truncation 4⟩, ⟨27967,.truncation 2⟩, ⟨31645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25674,.truncation 3⟩, ⟨30152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23335,.truncation 4⟩, ⟨27462,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25368,.truncation 3⟩, ⟨25369,.neighbor⟩, ⟨25370,.truncation 3⟩, ⟨25674,.neighbor⟩, ⟨29754,.truncation 1⟩, ⟨30152,.neighbor⟩, ⟨30260,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23327,.truncation 4⟩, ⟨27462,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25368,.truncation 3⟩, ⟨25369,.neighbor⟩, ⟨25370,.truncation 3⟩, ⟨25674,.neighbor⟩, ⟨29754,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23319,.truncation 4⟩, ⟨27462,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25352,.truncation 3⟩, ⟨25353,.neighbor⟩, ⟨25354,.truncation 3⟩, ⟨25674,.neighbor⟩, ⟨29754,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage693

namespace Stage694

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23335,.truncation 4⟩, ⟨27965,.truncation 2⟩, ⟨31644,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25671,.truncation 3⟩, ⟨30150,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23326,.truncation 4⟩, ⟨27459,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32444,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25367,.truncation 3⟩, ⟨25671,.neighbor⟩, ⟨29752,.truncation 1⟩, ⟨30150,.neighbor⟩, ⟨30258,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23317,.truncation 4⟩, ⟨27459,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33244,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25365,.truncation 3⟩, ⟨25671,.neighbor⟩, ⟨29752,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23308,.truncation 4⟩, ⟨27459,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34044,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25346,.truncation 3⟩, ⟨25347,.neighbor⟩, ⟨25348,.truncation 3⟩, ⟨25349,.neighbor⟩, ⟨25350,.truncation 3⟩, ⟨25671,.neighbor⟩, ⟨29752,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage694

private def plans : List Plan := [⟨Stage693.overrides,Stage693.pieces⟩, ⟨Stage694.overrides,Stage694.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 694 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2293 (ordinaryHeadBands% 2293,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 692 Rebate800OrdinaryScanReads690To692.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 692<headSlot k) (high : headSlot k≤694) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 693 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 694 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 693=2293 by decide +kernel] at lower
  rw [show firstHeadScore 694=2294 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2293≤k := lower.trans starts
  have beforeEnd : k<2302 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 692 694
    Rebate800OrdinaryScanReads690To692.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads692To694

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads694To696

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage695

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23331,.truncation 4⟩, ⟨27963,.truncation 2⟩, ⟨31643,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25668,.truncation 3⟩, ⟨30148,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23322,.truncation 4⟩, ⟨27456,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32443,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25364,.truncation 3⟩, ⟨25668,.neighbor⟩, ⟨29750,.truncation 1⟩, ⟨30148,.neighbor⟩, ⟨30257,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23313,.truncation 4⟩, ⟨27456,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33243,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25361,.truncation 3⟩, ⟨25362,.neighbor⟩, ⟨25363,.truncation 3⟩, ⟨25668,.neighbor⟩, ⟨29750,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23305,.truncation 4⟩, ⟨27456,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34043,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25343,.truncation 3⟩, ⟨25344,.neighbor⟩, ⟨25346,.truncation 3⟩, ⟨25668,.neighbor⟩, ⟨29750,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage695

namespace Stage696

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23306,.truncation 4⟩, ⟨27960,.truncation 2⟩, ⟨31642,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25664,.truncation 3⟩, ⟨30146,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23293,.truncation 4⟩, ⟨27453,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32442,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25360,.truncation 3⟩, ⟨25362,.neighbor⟩, ⟨25363,.truncation 3⟩, ⟨25664,.neighbor⟩, ⟨29748,.truncation 1⟩, ⟨30146,.neighbor⟩, ⟨30256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23280,.truncation 4⟩, ⟨27453,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33242,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25360,.truncation 3⟩, ⟨25664,.neighbor⟩, ⟨29748,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23267,.truncation 4⟩, ⟨27453,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34042,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25341,.truncation 3⟩, ⟨25342,.neighbor⟩, ⟨25343,.truncation 3⟩, ⟨25664,.neighbor⟩, ⟨29748,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage696

private def plans : List Plan := [⟨Stage695.overrides,Stage695.pieces⟩, ⟨Stage696.overrides,Stage696.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 696 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2295 (ordinaryHeadBands% 2295,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 694 Rebate800OrdinaryScanReads692To694.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 694<headSlot k) (high : headSlot k≤696) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 695 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 696 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 695=2295 by decide +kernel] at lower
  rw [show firstHeadScore 696=2296 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2295≤k := lower.trans starts
  have beforeEnd : k<2304 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 694 696
    Rebate800OrdinaryScanReads692To694.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads694To696

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads696To698

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage697

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23329,.truncation 4⟩, ⟨27958,.truncation 2⟩, ⟨31641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25661,.truncation 3⟩, ⟨30144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23321,.truncation 4⟩, ⟨27450,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25355,.truncation 3⟩, ⟨25358,.neighbor⟩, ⟨25359,.truncation 3⟩, ⟨25661,.neighbor⟩, ⟨29746,.truncation 1⟩, ⟨30144,.neighbor⟩, ⟨30254,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23313,.truncation 4⟩, ⟨27450,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25354,.truncation 3⟩, ⟨25661,.neighbor⟩, ⟨29746,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23305,.truncation 4⟩, ⟨27450,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25340,.truncation 3⟩, ⟨25661,.neighbor⟩, ⟨29746,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage697

namespace Stage698

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23307,.truncation 4⟩, ⟨27956,.truncation 2⟩, ⟨31640,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25658,.truncation 3⟩, ⟨30142,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23296,.truncation 4⟩, ⟨27447,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32440,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25354,.truncation 3⟩, ⟨25658,.neighbor⟩, ⟨29744,.truncation 1⟩, ⟨30142,.neighbor⟩, ⟨30253,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23286,.truncation 4⟩, ⟨27447,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33240,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25352,.truncation 3⟩, ⟨25658,.neighbor⟩, ⟨29744,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23274,.truncation 4⟩, ⟨27447,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34040,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25336,.truncation 3⟩, ⟨25658,.neighbor⟩, ⟨29744,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage698

private def plans : List Plan := [⟨Stage697.overrides,Stage697.pieces⟩, ⟨Stage698.overrides,Stage698.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 698 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2297 (ordinaryHeadBands% 2297,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 696 Rebate800OrdinaryScanReads694To696.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 696<headSlot k) (high : headSlot k≤698) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 697 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 698 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 697=2297 by decide +kernel] at lower
  rw [show firstHeadScore 698=2298 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2297≤k := lower.trans starts
  have beforeEnd : k<2306 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 696 698
    Rebate800OrdinaryScanReads694To696.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads696To698

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads698To700

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage699

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23314,.truncation 4⟩, ⟨27953,.truncation 2⟩, ⟨31639,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25654,.truncation 3⟩, ⟨30140,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23305,.truncation 4⟩, ⟨27444,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32439,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25350,.truncation 3⟩, ⟨25654,.neighbor⟩, ⟨29742,.truncation 1⟩, ⟨30140,.neighbor⟩, ⟨30252,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23297,.truncation 4⟩, ⟨27444,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33239,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25346,.truncation 3⟩, ⟨25347,.neighbor⟩, ⟨25348,.truncation 3⟩, ⟨25349,.neighbor⟩, ⟨25350,.truncation 3⟩, ⟨25654,.neighbor⟩, ⟨29742,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23288,.truncation 4⟩, ⟨27444,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34039,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25332,.truncation 3⟩, ⟨25335,.neighbor⟩, ⟨25336,.truncation 3⟩, ⟨25654,.neighbor⟩, ⟨29742,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage699

namespace Stage700

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23307,.truncation 4⟩, ⟨27951,.truncation 2⟩, ⟨31638,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25651,.truncation 3⟩, ⟨30138,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23297,.truncation 4⟩, ⟨27441,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32438,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25346,.truncation 3⟩, ⟨25347,.neighbor⟩, ⟨25348,.truncation 3⟩, ⟨25651,.neighbor⟩, ⟨29740,.truncation 1⟩, ⟨30138,.neighbor⟩, ⟨30250,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23288,.truncation 4⟩, ⟨27441,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33238,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25343,.truncation 3⟩, ⟨25344,.neighbor⟩, ⟨25346,.truncation 3⟩, ⟨25651,.neighbor⟩, ⟨29740,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23279,.truncation 4⟩, ⟨27441,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34038,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25329,.truncation 3⟩, ⟨25330,.neighbor⟩, ⟨25331,.truncation 3⟩, ⟨25651,.neighbor⟩, ⟨29740,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage700

private def plans : List Plan := [⟨Stage699.overrides,Stage699.pieces⟩, ⟨Stage700.overrides,Stage700.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 700 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2299 (ordinaryHeadBands% 2299,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 698 Rebate800OrdinaryScanReads696To698.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 698<headSlot k) (high : headSlot k≤700) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 699 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 700 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 699=2299 by decide +kernel] at lower
  rw [show firstHeadScore 700=2300 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2299≤k := lower.trans starts
  have beforeEnd : k<2308 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 698 700
    Rebate800OrdinaryScanReads696To698.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads698To700

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads700To702

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage701

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23288,.truncation 4⟩, ⟨27949,.truncation 2⟩, ⟨31637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25648,.truncation 3⟩, ⟨30136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23276,.truncation 4⟩, ⟨27438,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25341,.truncation 3⟩, ⟨25342,.neighbor⟩, ⟨25343,.truncation 3⟩, ⟨25648,.neighbor⟩, ⟨29738,.truncation 1⟩, ⟨30136,.neighbor⟩, ⟨30249,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23264,.truncation 4⟩, ⟨27438,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25341,.truncation 3⟩, ⟨25342,.neighbor⟩, ⟨25343,.truncation 3⟩, ⟨25648,.neighbor⟩, ⟨29738,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23252,.truncation 4⟩, ⟨27438,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25324,.truncation 3⟩, ⟨25325,.neighbor⟩, ⟨25326,.truncation 3⟩, ⟨25648,.neighbor⟩, ⟨29738,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage701

namespace Stage702

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23300,.truncation 4⟩, ⟨27946,.truncation 2⟩, ⟨31636,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25644,.truncation 3⟩, ⟨30134,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23291,.truncation 4⟩, ⟨27435,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32436,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25341,.truncation 3⟩, ⟨25644,.neighbor⟩, ⟨29736,.truncation 1⟩, ⟨30134,.neighbor⟩, ⟨30248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23282,.truncation 4⟩, ⟨27435,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33236,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25340,.truncation 3⟩, ⟨25644,.neighbor⟩, ⟨29736,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23274,.truncation 4⟩, ⟨27435,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34036,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25320,.truncation 3⟩, ⟨25321,.neighbor⟩, ⟨25323,.truncation 3⟩, ⟨25644,.neighbor⟩, ⟨29736,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage702

private def plans : List Plan := [⟨Stage701.overrides,Stage701.pieces⟩, ⟨Stage702.overrides,Stage702.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 702 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2301 (ordinaryHeadBands% 2301,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 700 Rebate800OrdinaryScanReads698To700.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 700<headSlot k) (high : headSlot k≤702) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 701 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 702 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 701=2301 by decide +kernel] at lower
  rw [show firstHeadScore 702=2302 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2301≤k := lower.trans starts
  have beforeEnd : k<2310 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 700 702
    Rebate800OrdinaryScanReads698To700.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads700To702

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads702To704

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage703

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23287,.truncation 4⟩, ⟨27944,.truncation 2⟩, ⟨31635,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25641,.truncation 3⟩, ⟨30132,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23277,.truncation 4⟩, ⟨27432,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32435,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25338,.truncation 3⟩, ⟨25641,.neighbor⟩, ⟨29734,.truncation 1⟩, ⟨30132,.neighbor⟩, ⟨30246,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23267,.truncation 4⟩, ⟨27432,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33235,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25336,.truncation 3⟩, ⟨25641,.neighbor⟩, ⟨29734,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23256,.truncation 4⟩, ⟨27432,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34035,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25315,.truncation 3⟩, ⟨25317,.neighbor⟩, ⟨25319,.truncation 3⟩, ⟨25641,.neighbor⟩, ⟨29734,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage703

namespace Stage704

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23281,.truncation 4⟩, ⟨27942,.truncation 2⟩, ⟨31634,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25638,.truncation 3⟩, ⟨30130,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23270,.truncation 4⟩, ⟨27429,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32434,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25333,.truncation 3⟩, ⟨25334,.neighbor⟩, ⟨25336,.truncation 3⟩, ⟨25638,.neighbor⟩, ⟨29732,.truncation 1⟩, ⟨30130,.neighbor⟩, ⟨30245,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23258,.truncation 4⟩, ⟨27429,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33234,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25333,.truncation 3⟩, ⟨25335,.neighbor⟩, ⟨25336,.truncation 3⟩, ⟨25638,.neighbor⟩, ⟨29732,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23248,.truncation 4⟩, ⟨27429,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34034,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25313,.truncation 3⟩, ⟨25638,.neighbor⟩, ⟨29732,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage704

private def plans : List Plan := [⟨Stage703.overrides,Stage703.pieces⟩, ⟨Stage704.overrides,Stage704.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 704 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2303 (ordinaryHeadBands% 2303,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 702 Rebate800OrdinaryScanReads700To702.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 702<headSlot k) (high : headSlot k≤704) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 703 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 704 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 703=2303 by decide +kernel] at lower
  rw [show firstHeadScore 704=2304 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2303≤k := lower.trans starts
  have beforeEnd : k<2312 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 702 704
    Rebate800OrdinaryScanReads700To702.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads702To704

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads704To706

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage705

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23285,.truncation 4⟩, ⟨27939,.truncation 2⟩, ⟨31633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25634,.truncation 3⟩, ⟨30128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23275,.truncation 4⟩, ⟨27426,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25331,.truncation 3⟩, ⟨25634,.neighbor⟩, ⟨29730,.truncation 1⟩, ⟨30128,.neighbor⟩, ⟨30244,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23266,.truncation 4⟩, ⟨27426,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25329,.truncation 3⟩, ⟨25330,.neighbor⟩, ⟨25331,.truncation 3⟩, ⟨25634,.neighbor⟩, ⟨29730,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23257,.truncation 4⟩, ⟨27426,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25309,.truncation 3⟩, ⟨25310,.neighbor⟩, ⟨25312,.truncation 3⟩, ⟨25634,.neighbor⟩, ⟨29730,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage705

namespace Stage706

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23280,.truncation 4⟩, ⟨27937,.truncation 2⟩, ⟨31632,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25631,.truncation 3⟩, ⟨30126,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23270,.truncation 4⟩, ⟨27423,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32432,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25324,.truncation 3⟩, ⟨25325,.neighbor⟩, ⟨25326,.truncation 3⟩, ⟨25327,.neighbor⟩, ⟨25328,.truncation 3⟩, ⟨25631,.neighbor⟩, ⟨29728,.truncation 1⟩, ⟨30126,.neighbor⟩, ⟨30242,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23261,.truncation 4⟩, ⟨27423,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33232,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25324,.truncation 3⟩, ⟨25325,.neighbor⟩, ⟨25326,.truncation 3⟩, ⟨25327,.neighbor⟩, ⟨25328,.truncation 3⟩, ⟨25631,.neighbor⟩, ⟨29728,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23252,.truncation 4⟩, ⟨27423,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34032,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25304,.truncation 3⟩, ⟨25307,.neighbor⟩, ⟨25308,.truncation 3⟩, ⟨25631,.neighbor⟩, ⟨29728,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage706

private def plans : List Plan := [⟨Stage705.overrides,Stage705.pieces⟩, ⟨Stage706.overrides,Stage706.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 706 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2305 (ordinaryHeadBands% 2305,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 704 Rebate800OrdinaryScanReads702To704.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 704<headSlot k) (high : headSlot k≤706) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 705 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 706 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 705=2305 by decide +kernel] at lower
  rw [show firstHeadScore 706=2306 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2305≤k := lower.trans starts
  have beforeEnd : k<2314 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 704 706
    Rebate800OrdinaryScanReads702To704.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads704To706

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads706To708

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage707

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23277,.truncation 4⟩, ⟨27935,.truncation 2⟩, ⟨31631,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25628,.truncation 3⟩, ⟨30124,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23268,.truncation 4⟩, ⟨27420,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32431,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25323,.truncation 3⟩, ⟨25628,.neighbor⟩, ⟨29726,.truncation 1⟩, ⟨30124,.neighbor⟩, ⟨30241,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23259,.truncation 4⟩, ⟨27420,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33231,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25323,.truncation 3⟩, ⟨25628,.neighbor⟩, ⟨29726,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23249,.truncation 4⟩, ⟨27420,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34031,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25297,.truncation 3⟩, ⟨25298,.neighbor⟩, ⟨25300,.truncation 3⟩, ⟨25628,.neighbor⟩, ⟨29726,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage707

namespace Stage708

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23286,.truncation 4⟩, ⟨27932,.truncation 2⟩, ⟨31630,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25624,.truncation 3⟩, ⟨30122,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23279,.truncation 4⟩, ⟨27417,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32430,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25315,.truncation 3⟩, ⟨25317,.neighbor⟩, ⟨25319,.truncation 3⟩, ⟨25624,.neighbor⟩, ⟨29724,.truncation 1⟩, ⟨30122,.neighbor⟩, ⟨30240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23273,.truncation 4⟩, ⟨27417,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33230,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25314,.truncation 3⟩, ⟨25317,.neighbor⟩, ⟨25318,.truncation 3⟩, ⟨25624,.neighbor⟩, ⟨29724,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23266,.truncation 4⟩, ⟨27417,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34030,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25296,.truncation 3⟩, ⟨25624,.neighbor⟩, ⟨29724,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage708

private def plans : List Plan := [⟨Stage707.overrides,Stage707.pieces⟩, ⟨Stage708.overrides,Stage708.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 708 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2307 (ordinaryHeadBands% 2307,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 706 Rebate800OrdinaryScanReads704To706.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 706<headSlot k) (high : headSlot k≤708) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 707 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 708 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 707=2307 by decide +kernel] at lower
  rw [show firstHeadScore 708=2308 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2307≤k := lower.trans starts
  have beforeEnd : k<2316 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 706 708
    Rebate800OrdinaryScanReads704To706.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads706To708

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads708To710

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage709

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23262,.truncation 4⟩, ⟨27930,.truncation 2⟩, ⟨31629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25621,.truncation 3⟩, ⟨30120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23251,.truncation 4⟩, ⟨27414,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25312,.truncation 3⟩, ⟨25621,.neighbor⟩, ⟨29722,.truncation 1⟩, ⟨30120,.neighbor⟩, ⟨30238,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23241,.truncation 4⟩, ⟨27414,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25312,.truncation 3⟩, ⟨25621,.neighbor⟩, ⟨29722,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23230,.truncation 4⟩, ⟨27414,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25293,.truncation 3⟩, ⟨25294,.neighbor⟩, ⟨25296,.truncation 3⟩, ⟨25621,.neighbor⟩, ⟨29722,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage709

namespace Stage710

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23266,.truncation 4⟩, ⟨27928,.truncation 2⟩, ⟨31628,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25618,.truncation 3⟩, ⟨30118,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23258,.truncation 4⟩, ⟨27411,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32428,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25309,.truncation 3⟩, ⟨25310,.neighbor⟩, ⟨25312,.truncation 3⟩, ⟨25618,.neighbor⟩, ⟨29720,.truncation 1⟩, ⟨30118,.neighbor⟩, ⟨30237,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23249,.truncation 4⟩, ⟨27411,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33228,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25309,.truncation 3⟩, ⟨25310,.neighbor⟩, ⟨25312,.truncation 3⟩, ⟨25618,.neighbor⟩, ⟨29720,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23240,.truncation 4⟩, ⟨27411,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34028,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25291,.truncation 3⟩, ⟨25618,.neighbor⟩, ⟨29720,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage710

private def plans : List Plan := [⟨Stage709.overrides,Stage709.pieces⟩, ⟨Stage710.overrides,Stage710.pieces⟩]

def packed := Rebate800OrdinaryBoundary710.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2309 (ordinaryHeadBands% 2309,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 708 Rebate800OrdinaryScanReads706To708.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 708<headSlot k) (high : headSlot k≤710) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 709 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 710 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 709=2309 by decide +kernel] at lower
  rw [show firstHeadScore 710=2310 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2309≤k := lower.trans starts
  have beforeEnd : k<2318 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 708 710
    Rebate800OrdinaryScanReads706To708.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads708To710

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch678To710

theorem certified : Rebate800StageReads.CertifiedBlock 25000 678 710 Rebate800OrdinaryBoundary678.packed Rebate800OrdinaryBoundary710.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads678To680.block).append Rebate800OrdinaryScanReads680To682.block).append Rebate800OrdinaryScanReads682To684.block).append Rebate800OrdinaryScanReads684To686.block).append Rebate800OrdinaryScanReads686To688.block).append Rebate800OrdinaryScanReads688To690.block).append Rebate800OrdinaryScanReads690To692.block).append Rebate800OrdinaryScanReads692To694.block).append Rebate800OrdinaryScanReads694To696.block).append Rebate800OrdinaryScanReads696To698.block).append Rebate800OrdinaryScanReads698To700.block).append Rebate800OrdinaryScanReads700To702.block).append Rebate800OrdinaryScanReads702To704.block).append Rebate800OrdinaryScanReads704To706.block).append Rebate800OrdinaryScanReads706To708.block).append Rebate800OrdinaryScanReads708To710.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch678To710
