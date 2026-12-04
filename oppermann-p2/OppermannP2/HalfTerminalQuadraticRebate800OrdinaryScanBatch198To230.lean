import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary198
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary230

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads198To200

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage199

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25441,.truncation 4⟩, ⟨29066,.truncation 2⟩, ⟨32139,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27268,.truncation 3⟩, ⟨30865,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25435,.truncation 4⟩, ⟨28915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32939,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27152,.truncation 3⟩, ⟨27267,.neighbor⟩, ⟨30713,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25429,.truncation 4⟩, ⟨28915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33739,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27152,.truncation 3⟩, ⟨27267,.neighbor⟩, ⟨30713,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25423,.truncation 4⟩, ⟨28915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27147,.truncation 3⟩, ⟨27148,.neighbor⟩, ⟨27151,.truncation 3⟩, ⟨27267,.neighbor⟩, ⟨30713,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage199

namespace Stage200

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25444,.truncation 4⟩, ⟨29064,.truncation 2⟩, ⟨32138,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27264,.truncation 3⟩, ⟨30864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25440,.truncation 4⟩, ⟨28912,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32938,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27144,.truncation 3⟩, ⟨27264,.neighbor⟩, ⟨30711,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25436,.truncation 4⟩, ⟨28912,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33738,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27144,.truncation 3⟩, ⟨27264,.neighbor⟩, ⟨30711,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25431,.truncation 4⟩, ⟨28912,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27140,.truncation 3⟩, ⟨27141,.neighbor⟩, ⟨27143,.truncation 3⟩, ⟨27264,.neighbor⟩, ⟨30711,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage200

private def plans : List Plan := [⟨Stage199.overrides,Stage199.pieces⟩, ⟨Stage200.overrides,Stage200.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 200 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1799 (ordinaryHeadBands% 1799,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 198 Rebate800OrdinaryBoundary198.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 198<headSlot k) (high : headSlot k≤200) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 199 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 200 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 199=1799 by decide +kernel] at lower
  rw [show firstHeadScore 200=1800 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1799≤k := lower.trans starts
  have beforeEnd : k<1808 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 198 200
    Rebate800OrdinaryBoundary198.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads198To200

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads200To202

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage201

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25399,.truncation 4⟩, ⟨29062,.truncation 2⟩, ⟨32137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27261,.truncation 3⟩, ⟨30863,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25386,.truncation 4⟩, ⟨28909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27140,.truncation 3⟩, ⟨27261,.neighbor⟩, ⟨30709,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25373,.truncation 4⟩, ⟨28909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27140,.truncation 3⟩, ⟨27261,.neighbor⟩, ⟨30709,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25360,.truncation 4⟩, ⟨28909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27139,.truncation 3⟩, ⟨27261,.neighbor⟩, ⟨30709,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage201

namespace Stage202

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25394,.truncation 4⟩, ⟨29060,.truncation 2⟩, ⟨32136,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27258,.truncation 3⟩, ⟨30862,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25381,.truncation 4⟩, ⟨28907,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32936,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27137,.truncation 3⟩, ⟨27258,.neighbor⟩, ⟨30708,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25368,.truncation 4⟩, ⟨28907,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33736,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27137,.truncation 3⟩, ⟨27258,.neighbor⟩, ⟨30708,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25355,.truncation 4⟩, ⟨28907,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27136,.truncation 3⟩, ⟨27258,.neighbor⟩, ⟨30708,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage202

private def plans : List Plan := [⟨Stage201.overrides,Stage201.pieces⟩, ⟨Stage202.overrides,Stage202.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 202 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1801 (ordinaryHeadBands% 1801,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 200 Rebate800OrdinaryScanReads198To200.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 200<headSlot k) (high : headSlot k≤202) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 201 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 202 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 201=1801 by decide +kernel] at lower
  rw [show firstHeadScore 202=1802 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1801≤k := lower.trans starts
  have beforeEnd : k<1810 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 200 202
    Rebate800OrdinaryScanReads198To200.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads200To202

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads202To204

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage203

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25436,.truncation 4⟩, ⟨29058,.truncation 2⟩, ⟨32135,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27255,.truncation 3⟩, ⟨30860,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25433,.truncation 4⟩, ⟨28904,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32935,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27128,.truncation 3⟩, ⟨27129,.neighbor⟩, ⟨27130,.truncation 3⟩, ⟨27255,.neighbor⟩, ⟨30705,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25429,.truncation 4⟩, ⟨28904,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33735,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27128,.truncation 3⟩, ⟨27129,.neighbor⟩, ⟨27130,.truncation 3⟩, ⟨27255,.neighbor⟩, ⟨30705,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25426,.truncation 4⟩, ⟨28904,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27128,.truncation 3⟩, ⟨27255,.neighbor⟩, ⟨30705,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage203

namespace Stage204

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25426,.truncation 4⟩, ⟨29055,.truncation 2⟩, ⟨32134,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27251,.truncation 3⟩, ⟨30859,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25421,.truncation 4⟩, ⟨28900,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32934,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27121,.truncation 3⟩, ⟨27251,.neighbor⟩, ⟨30703,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25417,.truncation 4⟩, ⟨28900,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33734,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27121,.truncation 3⟩, ⟨27251,.neighbor⟩, ⟨30703,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25412,.truncation 4⟩, ⟨28900,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27121,.truncation 3⟩, ⟨27251,.neighbor⟩, ⟨30703,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage204

private def plans : List Plan := [⟨Stage203.overrides,Stage203.pieces⟩, ⟨Stage204.overrides,Stage204.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 204 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1803 (ordinaryHeadBands% 1803,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 202 Rebate800OrdinaryScanReads200To202.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 202<headSlot k) (high : headSlot k≤204) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 203 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 204 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 203=1803 by decide +kernel] at lower
  rw [show firstHeadScore 204=1804 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1803≤k := lower.trans starts
  have beforeEnd : k<1812 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 202 204
    Rebate800OrdinaryScanReads200To202.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads202To204

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads204To206

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage205

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25400,.truncation 4⟩, ⟨29053,.truncation 2⟩, ⟨32133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27248,.truncation 3⟩, ⟨30858,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25391,.truncation 4⟩, ⟨28897,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27117,.truncation 3⟩, ⟨27248,.neighbor⟩, ⟨30701,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25382,.truncation 4⟩, ⟨28897,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27117,.truncation 3⟩, ⟨27248,.neighbor⟩, ⟨30701,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25372,.truncation 4⟩, ⟨28897,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27117,.truncation 3⟩, ⟨27248,.neighbor⟩, ⟨30701,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage205

namespace Stage206

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25409,.truncation 4⟩, ⟨29051,.truncation 2⟩, ⟨32132,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27245,.truncation 3⟩, ⟨30857,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25402,.truncation 4⟩, ⟨28894,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32932,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27117,.truncation 3⟩, ⟨27245,.neighbor⟩, ⟨30699,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25395,.truncation 4⟩, ⟨28894,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33732,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27116,.truncation 3⟩, ⟨27245,.neighbor⟩, ⟨30699,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25388,.truncation 4⟩, ⟨28894,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27113,.truncation 3⟩, ⟨27245,.neighbor⟩, ⟨30699,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage206

private def plans : List Plan := [⟨Stage205.overrides,Stage205.pieces⟩, ⟨Stage206.overrides,Stage206.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 206 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1805 (ordinaryHeadBands% 1805,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 204 Rebate800OrdinaryScanReads202To204.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 204<headSlot k) (high : headSlot k≤206) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 205 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 206 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 205=1805 by decide +kernel] at lower
  rw [show firstHeadScore 206=1806 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1805≤k := lower.trans starts
  have beforeEnd : k<1814 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 204 206
    Rebate800OrdinaryScanReads202To204.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads204To206

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads206To208

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage207

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25390,.truncation 4⟩, ⟨29049,.truncation 2⟩, ⟨32131,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27242,.truncation 3⟩, ⟨30856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25380,.truncation 4⟩, ⟨28892,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32931,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27113,.truncation 3⟩, ⟨27242,.neighbor⟩, ⟨30698,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25371,.truncation 4⟩, ⟨28892,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33731,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27113,.truncation 3⟩, ⟨27242,.neighbor⟩, ⟨30698,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25361,.truncation 4⟩, ⟨28892,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27113,.truncation 3⟩, ⟨27242,.neighbor⟩, ⟨30698,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage207

namespace Stage208

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25385,.truncation 4⟩, ⟨29047,.truncation 2⟩, ⟨32130,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27239,.truncation 3⟩, ⟨30855,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25376,.truncation 4⟩, ⟨28889,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32930,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27113,.truncation 3⟩, ⟨27239,.neighbor⟩, ⟨30696,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25366,.truncation 4⟩, ⟨28889,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33730,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27113,.truncation 3⟩, ⟨27239,.neighbor⟩, ⟨30696,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25356,.truncation 4⟩, ⟨28889,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27110,.truncation 3⟩, ⟨27112,.neighbor⟩, ⟨27113,.truncation 3⟩, ⟨27239,.neighbor⟩, ⟨30696,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage208

private def plans : List Plan := [⟨Stage207.overrides,Stage207.pieces⟩, ⟨Stage208.overrides,Stage208.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 208 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1807 (ordinaryHeadBands% 1807,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 206 Rebate800OrdinaryScanReads204To206.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 206<headSlot k) (high : headSlot k≤208) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 207 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 208 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 207=1807 by decide +kernel] at lower
  rw [show firstHeadScore 208=1808 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1807≤k := lower.trans starts
  have beforeEnd : k<1816 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 206 208
    Rebate800OrdinaryScanReads204To206.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads206To208

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads208To210

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage209

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25404,.truncation 4⟩, ⟨29045,.truncation 2⟩, ⟨32129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27236,.truncation 3⟩, ⟨30853,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25398,.truncation 4⟩, ⟨28886,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27104,.truncation 3⟩, ⟨27236,.neighbor⟩, ⟨30694,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25393,.truncation 4⟩, ⟨28886,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27104,.truncation 3⟩, ⟨27236,.neighbor⟩, ⟨30694,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25388,.truncation 4⟩, ⟨28886,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27102,.truncation 3⟩, ⟨27236,.neighbor⟩, ⟨30694,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage209

namespace Stage210

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25405,.truncation 4⟩, ⟨29042,.truncation 2⟩, ⟨32128,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27232,.truncation 3⟩, ⟨30852,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25401,.truncation 4⟩, ⟨28883,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32928,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27097,.truncation 3⟩, ⟨27098,.neighbor⟩, ⟨27101,.truncation 3⟩, ⟨27232,.neighbor⟩, ⟨30691,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25397,.truncation 4⟩, ⟨28883,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33728,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27097,.truncation 3⟩, ⟨27098,.neighbor⟩, ⟨27101,.truncation 3⟩, ⟨27232,.neighbor⟩, ⟨30691,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25393,.truncation 4⟩, ⟨28883,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27097,.truncation 3⟩, ⟨27100,.neighbor⟩, ⟨27101,.truncation 3⟩, ⟨27232,.neighbor⟩, ⟨30691,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage210

private def plans : List Plan := [⟨Stage209.overrides,Stage209.pieces⟩, ⟨Stage210.overrides,Stage210.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 210 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1809 (ordinaryHeadBands% 1809,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 208 Rebate800OrdinaryScanReads206To208.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 208<headSlot k) (high : headSlot k≤210) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 209 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 210 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 209=1809 by decide +kernel] at lower
  rw [show firstHeadScore 210=1810 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1809≤k := lower.trans starts
  have beforeEnd : k<1818 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 208 210
    Rebate800OrdinaryScanReads206To208.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads208To210

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads210To212

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage211

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25385,.truncation 4⟩, ⟨29040,.truncation 2⟩, ⟨32127,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27229,.truncation 3⟩, ⟨30851,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25378,.truncation 4⟩, ⟨28879,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32927,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27097,.truncation 3⟩, ⟨27229,.neighbor⟩, ⟨30689,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25370,.truncation 4⟩, ⟨28879,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33727,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27097,.truncation 3⟩, ⟨27229,.neighbor⟩, ⟨30689,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25363,.truncation 4⟩, ⟨28879,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27097,.truncation 3⟩, ⟨27229,.neighbor⟩, ⟨30689,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage211

namespace Stage212

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25396,.truncation 4⟩, ⟨29038,.truncation 2⟩, ⟨32126,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27226,.truncation 3⟩, ⟨30849,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25392,.truncation 4⟩, ⟨28876,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32926,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27089,.truncation 3⟩, ⟨27226,.neighbor⟩, ⟨30687,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25388,.truncation 4⟩, ⟨28876,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33726,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27089,.truncation 3⟩, ⟨27226,.neighbor⟩, ⟨30687,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25384,.truncation 4⟩, ⟨28876,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27089,.truncation 3⟩, ⟨27226,.neighbor⟩, ⟨30687,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage212

private def plans : List Plan := [⟨Stage211.overrides,Stage211.pieces⟩, ⟨Stage212.overrides,Stage212.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 212 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1811 (ordinaryHeadBands% 1811,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 210 Rebate800OrdinaryScanReads208To210.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 210<headSlot k) (high : headSlot k≤212) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 211 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 212 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 211=1811 by decide +kernel] at lower
  rw [show firstHeadScore 212=1812 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1811≤k := lower.trans starts
  have beforeEnd : k<1820 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 210 212
    Rebate800OrdinaryScanReads208To210.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads210To212

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads212To214

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage213

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25375,.truncation 4⟩, ⟨29035,.truncation 2⟩, ⟨32125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27223,.truncation 3⟩, ⟨30848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25367,.truncation 4⟩, ⟨28873,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27085,.truncation 3⟩, ⟨27086,.neighbor⟩, ⟨27089,.truncation 3⟩, ⟨27223,.neighbor⟩, ⟨30685,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25360,.truncation 4⟩, ⟨28873,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27085,.truncation 3⟩, ⟨27086,.neighbor⟩, ⟨27089,.truncation 3⟩, ⟨27223,.neighbor⟩, ⟨30685,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25353,.truncation 4⟩, ⟨28873,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27085,.truncation 3⟩, ⟨27223,.neighbor⟩, ⟨30685,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage213

namespace Stage214

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25380,.truncation 4⟩, ⟨29033,.truncation 2⟩, ⟨32124,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27219,.truncation 3⟩, ⟨30847,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25375,.truncation 4⟩, ⟨28870,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32924,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27079,.truncation 3⟩, ⟨27219,.neighbor⟩, ⟨30683,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25369,.truncation 4⟩, ⟨28870,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33724,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27079,.truncation 3⟩, ⟨27219,.neighbor⟩, ⟨30683,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25363,.truncation 4⟩, ⟨28870,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27078,.truncation 3⟩, ⟨27219,.neighbor⟩, ⟨30683,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage214

private def plans : List Plan := [⟨Stage213.overrides,Stage213.pieces⟩, ⟨Stage214.overrides,Stage214.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 214 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1813 (ordinaryHeadBands% 1813,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 212 Rebate800OrdinaryScanReads210To212.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 212<headSlot k) (high : headSlot k≤214) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 213 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 214 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 213=1813 by decide +kernel] at lower
  rw [show firstHeadScore 214=1814 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1813≤k := lower.trans starts
  have beforeEnd : k<1822 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 212 214
    Rebate800OrdinaryScanReads210To212.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads212To214

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads214To216

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage215

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25375,.truncation 4⟩, ⟨29031,.truncation 2⟩, ⟨32123,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27216,.truncation 3⟩, ⟨30846,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25370,.truncation 4⟩, ⟨28867,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32923,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27077,.truncation 3⟩, ⟨27216,.neighbor⟩, ⟨30681,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25364,.truncation 4⟩, ⟨28867,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33723,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27077,.truncation 3⟩, ⟨27216,.neighbor⟩, ⟨30681,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25358,.truncation 4⟩, ⟨28867,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27075,.truncation 3⟩, ⟨27216,.neighbor⟩, ⟨30681,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage215

namespace Stage216

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25094,.truncation 4⟩, ⟨29029,.truncation 2⟩, ⟨32122,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27213,.truncation 3⟩, ⟨30845,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25076,.truncation 4⟩, ⟨28865,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32922,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27077,.truncation 3⟩, ⟨27213,.neighbor⟩, ⟨30680,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25063,.truncation 4⟩, ⟨28865,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33722,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27077,.truncation 3⟩, ⟨27213,.neighbor⟩, ⟨30680,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25053,.truncation 4⟩, ⟨28865,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27074,.truncation 3⟩, ⟨27213,.neighbor⟩, ⟨30680,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage216

private def plans : List Plan := [⟨Stage215.overrides,Stage215.pieces⟩, ⟨Stage216.overrides,Stage216.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 216 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1815 (ordinaryHeadBands% 1815,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 214 Rebate800OrdinaryScanReads212To214.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 214<headSlot k) (high : headSlot k≤216) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 215 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 216 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 215=1815 by decide +kernel] at lower
  rw [show firstHeadScore 216=1816 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1815≤k := lower.trans starts
  have beforeEnd : k<1824 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 214 216
    Rebate800OrdinaryScanReads212To214.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads214To216

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads216To218

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage217

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25367,.truncation 4⟩, ⟨29027,.truncation 2⟩, ⟨32121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27210,.truncation 3⟩, ⟨30844,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25361,.truncation 4⟩, ⟨28862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27073,.truncation 3⟩, ⟨27210,.neighbor⟩, ⟨30678,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25355,.truncation 4⟩, ⟨28862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27073,.truncation 3⟩, ⟨27210,.neighbor⟩, ⟨30678,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25349,.truncation 4⟩, ⟨28862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27073,.truncation 3⟩, ⟨27210,.neighbor⟩, ⟨30678,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage217

namespace Stage218

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25261,.truncation 4⟩, ⟨29025,.truncation 2⟩, ⟨32120,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27207,.truncation 3⟩, ⟨30843,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25235,.truncation 4⟩, ⟨28859,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32920,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27073,.truncation 3⟩, ⟨27207,.neighbor⟩, ⟨30677,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25218,.truncation 4⟩, ⟨28859,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33720,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27073,.truncation 3⟩, ⟨27207,.neighbor⟩, ⟨30677,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25210,.truncation 4⟩, ⟨28859,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27069,.truncation 3⟩, ⟨27070,.neighbor⟩, ⟨27073,.truncation 3⟩, ⟨27207,.neighbor⟩, ⟨30677,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage218

private def plans : List Plan := [⟨Stage217.overrides,Stage217.pieces⟩, ⟨Stage218.overrides,Stage218.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 218 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1817 (ordinaryHeadBands% 1817,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 216 Rebate800OrdinaryScanReads214To216.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 216<headSlot k) (high : headSlot k≤218) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 217 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 218 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 217=1817 by decide +kernel] at lower
  rw [show firstHeadScore 218=1818 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1817≤k := lower.trans starts
  have beforeEnd : k<1826 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 216 218
    Rebate800OrdinaryScanReads214To216.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads216To218

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads218To220

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage219

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25302,.truncation 4⟩, ⟨29023,.truncation 2⟩, ⟨32119,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27205,.truncation 3⟩, ⟨30842,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25285,.truncation 4⟩, ⟨28857,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32919,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27069,.truncation 3⟩, ⟨27070,.neighbor⟩, ⟨27073,.truncation 3⟩, ⟨27205,.neighbor⟩, ⟨30675,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25268,.truncation 4⟩, ⟨28857,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33719,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27069,.truncation 3⟩, ⟨27070,.neighbor⟩, ⟨27073,.truncation 3⟩, ⟨27205,.neighbor⟩, ⟨30675,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25252,.truncation 4⟩, ⟨28857,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27069,.truncation 3⟩, ⟨27205,.neighbor⟩, ⟨30675,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage219

namespace Stage220

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25297,.truncation 4⟩, ⟨29022,.truncation 2⟩, ⟨32118,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27202,.truncation 3⟩, ⟨30841,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25280,.truncation 4⟩, ⟨28855,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32918,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27069,.truncation 3⟩, ⟨27202,.neighbor⟩, ⟨30674,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25263,.truncation 4⟩, ⟨28855,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33718,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27069,.truncation 3⟩, ⟨27202,.neighbor⟩, ⟨30674,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25246,.truncation 4⟩, ⟨28855,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27069,.truncation 3⟩, ⟨27202,.neighbor⟩, ⟨30674,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage220

private def plans : List Plan := [⟨Stage219.overrides,Stage219.pieces⟩, ⟨Stage220.overrides,Stage220.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 220 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1819 (ordinaryHeadBands% 1819,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 218 Rebate800OrdinaryScanReads216To218.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 218<headSlot k) (high : headSlot k≤220) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 219 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 220 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 219=1819 by decide +kernel] at lower
  rw [show firstHeadScore 220=1820 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1819≤k := lower.trans starts
  have beforeEnd : k<1828 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 218 220
    Rebate800OrdinaryScanReads216To218.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads218To220

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads220To222

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage221

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25338,.truncation 4⟩, ⟨29019,.truncation 2⟩, ⟨32117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27199,.truncation 3⟩, ⟨30840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25330,.truncation 4⟩, ⟨28852,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27069,.truncation 3⟩, ⟨27199,.neighbor⟩, ⟨30672,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25321,.truncation 4⟩, ⟨28852,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27069,.truncation 3⟩, ⟨27199,.neighbor⟩, ⟨30672,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25313,.truncation 4⟩, ⟨28852,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27065,.truncation 3⟩, ⟨27066,.neighbor⟩, ⟨27068,.truncation 3⟩, ⟨27199,.neighbor⟩, ⟨30672,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage221

namespace Stage222

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25352,.truncation 4⟩, ⟨29017,.truncation 2⟩, ⟨32116,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27195,.truncation 3⟩, ⟨30839,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25347,.truncation 4⟩, ⟨28849,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32916,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27065,.truncation 3⟩, ⟨27195,.neighbor⟩, ⟨30670,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25342,.truncation 4⟩, ⟨28849,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33716,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27065,.truncation 3⟩, ⟨27195,.neighbor⟩, ⟨30670,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25337,.truncation 4⟩, ⟨28849,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27061,.truncation 3⟩, ⟨27062,.neighbor⟩, ⟨27065,.truncation 3⟩, ⟨27195,.neighbor⟩, ⟨30670,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage222

private def plans : List Plan := [⟨Stage221.overrides,Stage221.pieces⟩, ⟨Stage222.overrides,Stage222.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 222 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1821 (ordinaryHeadBands% 1821,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 220 Rebate800OrdinaryScanReads218To220.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 220<headSlot k) (high : headSlot k≤222) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 221 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 222 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 221=1821 by decide +kernel] at lower
  rw [show firstHeadScore 222=1822 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1821≤k := lower.trans starts
  have beforeEnd : k<1830 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 220 222
    Rebate800OrdinaryScanReads218To220.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads220To222

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads222To224

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage223

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25163,.truncation 4⟩, ⟨29015,.truncation 2⟩, ⟨32115,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27192,.truncation 3⟩, ⟨30838,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25148,.truncation 4⟩, ⟨28846,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32915,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27065,.truncation 3⟩, ⟨27192,.neighbor⟩, ⟨30669,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25136,.truncation 4⟩, ⟨28846,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33715,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27061,.truncation 3⟩, ⟨27062,.neighbor⟩, ⟨27065,.truncation 3⟩, ⟨27192,.neighbor⟩, ⟨30669,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25127,.truncation 4⟩, ⟨28846,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27061,.truncation 3⟩, ⟨27063,.neighbor⟩, ⟨27064,.truncation 3⟩, ⟨27192,.neighbor⟩, ⟨30669,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage223

namespace Stage224

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25361,.truncation 4⟩, ⟨29013,.truncation 2⟩, ⟨32114,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27189,.truncation 3⟩, ⟨30836,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25360,.truncation 4⟩, ⟨28843,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32914,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27032,.truncation 3⟩, ⟨27033,.neighbor⟩, ⟨27035,.truncation 3⟩, ⟨27189,.neighbor⟩, ⟨30665,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25359,.truncation 4⟩, ⟨28843,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33714,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27032,.truncation 3⟩, ⟨27033,.neighbor⟩, ⟨27035,.truncation 3⟩, ⟨27189,.neighbor⟩, ⟨30665,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25358,.truncation 4⟩, ⟨28843,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27032,.truncation 3⟩, ⟨27189,.neighbor⟩, ⟨30665,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage224

private def plans : List Plan := [⟨Stage223.overrides,Stage223.pieces⟩, ⟨Stage224.overrides,Stage224.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 224 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1823 (ordinaryHeadBands% 1823,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 222 Rebate800OrdinaryScanReads220To222.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 222<headSlot k) (high : headSlot k≤224) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 223 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 224 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 223=1823 by decide +kernel] at lower
  rw [show firstHeadScore 224=1824 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1823≤k := lower.trans starts
  have beforeEnd : k<1832 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 222 224
    Rebate800OrdinaryScanReads220To222.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads222To224

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads224To226

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage225

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25330,.truncation 4⟩, ⟨29010,.truncation 2⟩, ⟨32113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27185,.truncation 3⟩, ⟨30835,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25323,.truncation 4⟩, ⟨28839,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27028,.truncation 3⟩, ⟨27185,.neighbor⟩, ⟨30663,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25317,.truncation 4⟩, ⟨28839,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27028,.truncation 3⟩, ⟨27185,.neighbor⟩, ⟨30663,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25310,.truncation 4⟩, ⟨28839,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27028,.truncation 3⟩, ⟨27185,.neighbor⟩, ⟨30663,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage225

namespace Stage226

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25144,.truncation 4⟩, ⟨29008,.truncation 2⟩, ⟨32112,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27183,.truncation 3⟩, ⟨30834,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25128,.truncation 4⟩, ⟨28837,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32912,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27028,.truncation 3⟩, ⟨27183,.neighbor⟩, ⟨30662,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25116,.truncation 4⟩, ⟨28837,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33712,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27028,.truncation 3⟩, ⟨27183,.neighbor⟩, ⟨30662,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25107,.truncation 4⟩, ⟨28837,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27028,.truncation 3⟩, ⟨27183,.neighbor⟩, ⟨30662,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage226

private def plans : List Plan := [⟨Stage225.overrides,Stage225.pieces⟩, ⟨Stage226.overrides,Stage226.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 226 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1825 (ordinaryHeadBands% 1825,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 224 Rebate800OrdinaryScanReads222To224.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 224<headSlot k) (high : headSlot k≤226) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 225 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 226 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 225=1825 by decide +kernel] at lower
  rw [show firstHeadScore 226=1826 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1825≤k := lower.trans starts
  have beforeEnd : k<1834 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 224 226
    Rebate800OrdinaryScanReads222To224.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads224To226

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads226To228

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage227

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25335,.truncation 4⟩, ⟨29006,.truncation 2⟩, ⟨32111,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27179,.truncation 3⟩, ⟨30833,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25331,.truncation 4⟩, ⟨28834,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32911,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27021,.truncation 3⟩, ⟨27179,.neighbor⟩, ⟨30660,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25327,.truncation 4⟩, ⟨28834,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33711,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27021,.truncation 3⟩, ⟨27179,.neighbor⟩, ⟨30660,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25323,.truncation 4⟩, ⟨28834,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27021,.truncation 3⟩, ⟨27179,.neighbor⟩, ⟨30660,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage227

namespace Stage228

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25285,.truncation 4⟩, ⟨29004,.truncation 2⟩, ⟨32110,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27176,.truncation 3⟩, ⟨30832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25271,.truncation 4⟩, ⟨28831,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32910,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27020,.truncation 3⟩, ⟨27176,.neighbor⟩, ⟨30658,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25257,.truncation 4⟩, ⟨28831,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33710,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27020,.truncation 3⟩, ⟨27176,.neighbor⟩, ⟨30658,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25245,.truncation 4⟩, ⟨28831,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27020,.truncation 3⟩, ⟨27176,.neighbor⟩, ⟨30658,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage228

private def plans : List Plan := [⟨Stage227.overrides,Stage227.pieces⟩, ⟨Stage228.overrides,Stage228.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 228 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1827 (ordinaryHeadBands% 1827,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 226 Rebate800OrdinaryScanReads224To226.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 226<headSlot k) (high : headSlot k≤228) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 227 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 228 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 227=1827 by decide +kernel] at lower
  rw [show firstHeadScore 228=1828 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1827≤k := lower.trans starts
  have beforeEnd : k<1836 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 226 228
    Rebate800OrdinaryScanReads224To226.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads226To228

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads228To230

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage229

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25326,.truncation 4⟩, ⟨29002,.truncation 2⟩, ⟨32109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27173,.truncation 3⟩, ⟨30831,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25322,.truncation 4⟩, ⟨28828,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27020,.truncation 3⟩, ⟨27173,.neighbor⟩, ⟨30656,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25317,.truncation 4⟩, ⟨28828,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27020,.truncation 3⟩, ⟨27173,.neighbor⟩, ⟨30656,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25313,.truncation 4⟩, ⟨28828,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27020,.truncation 3⟩, ⟨27173,.neighbor⟩, ⟨30656,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage229

namespace Stage230

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25321,.truncation 4⟩, ⟨29000,.truncation 2⟩, ⟨32108,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27170,.truncation 3⟩, ⟨30829,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25317,.truncation 4⟩, ⟨28825,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32908,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27020,.truncation 3⟩, ⟨27170,.neighbor⟩, ⟨30654,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25313,.truncation 4⟩, ⟨28825,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33708,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27020,.truncation 3⟩, ⟨27170,.neighbor⟩, ⟨30654,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25308,.truncation 4⟩, ⟨28825,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27020,.truncation 3⟩, ⟨27170,.neighbor⟩, ⟨30654,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage230

private def plans : List Plan := [⟨Stage229.overrides,Stage229.pieces⟩, ⟨Stage230.overrides,Stage230.pieces⟩]

def packed := Rebate800OrdinaryBoundary230.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1829 (ordinaryHeadBands% 1829,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 228 Rebate800OrdinaryScanReads226To228.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 228<headSlot k) (high : headSlot k≤230) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 229 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 230 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 229=1829 by decide +kernel] at lower
  rw [show firstHeadScore 230=1830 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1829≤k := lower.trans starts
  have beforeEnd : k<1838 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 228 230
    Rebate800OrdinaryScanReads226To228.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads228To230

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch198To230

theorem certified : Rebate800StageReads.CertifiedBlock 25000 198 230 Rebate800OrdinaryBoundary198.packed Rebate800OrdinaryBoundary230.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads198To200.block).append Rebate800OrdinaryScanReads200To202.block).append Rebate800OrdinaryScanReads202To204.block).append Rebate800OrdinaryScanReads204To206.block).append Rebate800OrdinaryScanReads206To208.block).append Rebate800OrdinaryScanReads208To210.block).append Rebate800OrdinaryScanReads210To212.block).append Rebate800OrdinaryScanReads212To214.block).append Rebate800OrdinaryScanReads214To216.block).append Rebate800OrdinaryScanReads216To218.block).append Rebate800OrdinaryScanReads218To220.block).append Rebate800OrdinaryScanReads220To222.block).append Rebate800OrdinaryScanReads222To224.block).append Rebate800OrdinaryScanReads224To226.block).append Rebate800OrdinaryScanReads226To228.block).append Rebate800OrdinaryScanReads228To230.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch198To230
