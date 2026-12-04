import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary870
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary902

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads870To872

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage871

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22557,.truncation 4⟩, ⟨27550,.truncation 2⟩, ⟨31467,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25079,.truncation 3⟩, ⟨29796,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22547,.truncation 4⟩, ⟨26933,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32267,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24785,.truncation 3⟩, ⟨25079,.neighbor⟩, ⟨29403,.truncation 1⟩, ⟨29796,.neighbor⟩, ⟨30020,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22536,.truncation 4⟩, ⟨26933,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33067,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24781,.truncation 3⟩, ⟨24783,.neighbor⟩, ⟨24785,.truncation 3⟩, ⟨25079,.neighbor⟩, ⟨29403,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22526,.truncation 4⟩, ⟨26933,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33867,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24753,.truncation 3⟩, ⟨24754,.neighbor⟩, ⟨24756,.truncation 3⟩, ⟨25079,.neighbor⟩, ⟨29403,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage871

namespace Stage872

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22543,.truncation 4⟩, ⟨27548,.truncation 2⟩, ⟨31466,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25076,.truncation 3⟩, ⟨29794,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22530,.truncation 4⟩, ⟨26930,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32266,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24781,.truncation 3⟩, ⟨24783,.neighbor⟩, ⟨24785,.truncation 3⟩, ⟨25076,.neighbor⟩, ⟨29401,.truncation 1⟩, ⟨29794,.neighbor⟩, ⟨30019,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22518,.truncation 4⟩, ⟨26930,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33066,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24778,.truncation 3⟩, ⟨24779,.neighbor⟩, ⟨24781,.truncation 3⟩, ⟨24783,.neighbor⟩, ⟨24784,.truncation 3⟩, ⟨25076,.neighbor⟩, ⟨29401,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22506,.truncation 4⟩, ⟨26930,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33866,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24752,.truncation 3⟩, ⟨24754,.neighbor⟩, ⟨24755,.truncation 3⟩, ⟨25076,.neighbor⟩, ⟨29401,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage872

private def plans : List Plan := [⟨Stage871.overrides,Stage871.pieces⟩, ⟨Stage872.overrides,Stage872.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 872 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2471 (ordinaryHeadBands% 2471,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 870 Rebate800OrdinaryBoundary870.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 870<headSlot k) (high : headSlot k≤872) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 871 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 872 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 871=2471 by decide +kernel] at lower
  rw [show firstHeadScore 872=2472 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2471≤k := lower.trans starts
  have beforeEnd : k<2480 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 870 872
    Rebate800OrdinaryBoundary870.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads870To872

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads872To874

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage873

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22547,.truncation 4⟩, ⟨27545,.truncation 2⟩, ⟨31465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25073,.truncation 3⟩, ⟨29792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22536,.truncation 4⟩, ⟨26927,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24777,.truncation 3⟩, ⟨24780,.neighbor⟩, ⟨24781,.truncation 3⟩, ⟨25073,.neighbor⟩, ⟨29399,.truncation 1⟩, ⟨29792,.neighbor⟩, ⟨30018,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22526,.truncation 4⟩, ⟨26927,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24777,.truncation 3⟩, ⟨24780,.neighbor⟩, ⟨24781,.truncation 3⟩, ⟨25073,.neighbor⟩, ⟨29399,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22515,.truncation 4⟩, ⟨26927,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24748,.truncation 3⟩, ⟨24749,.neighbor⟩, ⟨24750,.truncation 3⟩, ⟨25073,.neighbor⟩, ⟨29399,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage873

namespace Stage874

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22529,.truncation 4⟩, ⟨27543,.truncation 2⟩, ⟨31464,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25069,.truncation 3⟩, ⟨29790,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22516,.truncation 4⟩, ⟨26924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32264,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24771,.truncation 3⟩, ⟨24772,.neighbor⟩, ⟨24774,.truncation 3⟩, ⟨24775,.neighbor⟩, ⟨24777,.truncation 3⟩, ⟨24780,.neighbor⟩, ⟨24781,.truncation 3⟩, ⟨25069,.neighbor⟩, ⟨29398,.truncation 1⟩, ⟨29790,.neighbor⟩, ⟨30017,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22502,.truncation 4⟩, ⟨26924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33064,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24771,.truncation 3⟩, ⟨24773,.neighbor⟩, ⟨24774,.truncation 3⟩, ⟨25069,.neighbor⟩, ⟨29398,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22489,.truncation 4⟩, ⟨26924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33864,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24746,.truncation 3⟩, ⟨25069,.neighbor⟩, ⟨29398,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage874

private def plans : List Plan := [⟨Stage873.overrides,Stage873.pieces⟩, ⟨Stage874.overrides,Stage874.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 874 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2473 (ordinaryHeadBands% 2473,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 872 Rebate800OrdinaryScanReads870To872.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 872<headSlot k) (high : headSlot k≤874) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 873 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 874 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 873=2473 by decide +kernel] at lower
  rw [show firstHeadScore 874=2474 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2473≤k := lower.trans starts
  have beforeEnd : k<2482 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 872 874
    Rebate800OrdinaryScanReads870To872.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads872To874

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads874To876

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage875

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22536,.truncation 4⟩, ⟨27541,.truncation 2⟩, ⟨31463,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25066,.truncation 3⟩, ⟨29788,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22525,.truncation 4⟩, ⟨26922,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32263,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24771,.truncation 3⟩, ⟨24773,.neighbor⟩, ⟨24774,.truncation 3⟩, ⟨25066,.neighbor⟩, ⟨29395,.truncation 1⟩, ⟨29788,.neighbor⟩, ⟨30015,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22514,.truncation 4⟩, ⟨26922,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33063,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24769,.truncation 3⟩, ⟨25066,.neighbor⟩, ⟨29395,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22503,.truncation 4⟩, ⟨26922,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33863,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24741,.truncation 3⟩, ⟨24742,.neighbor⟩, ⟨24745,.truncation 3⟩, ⟨25066,.neighbor⟩, ⟨29395,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage875

namespace Stage876

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22534,.truncation 4⟩, ⟨27538,.truncation 2⟩, ⟨31462,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25063,.truncation 3⟩, ⟨29786,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22522,.truncation 4⟩, ⟨26918,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32262,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24767,.truncation 3⟩, ⟨25062,.neighbor⟩, ⟨29393,.truncation 1⟩, ⟨29786,.neighbor⟩, ⟨30014,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22512,.truncation 4⟩, ⟨26918,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33062,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24766,.truncation 3⟩, ⟨25062,.neighbor⟩, ⟨29393,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22501,.truncation 4⟩, ⟨26918,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33862,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24737,.truncation 3⟩, ⟨24738,.neighbor⟩, ⟨24739,.truncation 3⟩, ⟨24740,.neighbor⟩, ⟨24741,.truncation 3⟩, ⟨25062,.neighbor⟩, ⟨29393,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage876

private def plans : List Plan := [⟨Stage875.overrides,Stage875.pieces⟩, ⟨Stage876.overrides,Stage876.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 876 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2475 (ordinaryHeadBands% 2475,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 874 Rebate800OrdinaryScanReads872To874.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 874<headSlot k) (high : headSlot k≤876) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 875 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 876 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 875=2475 by decide +kernel] at lower
  rw [show firstHeadScore 876=2476 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2475≤k := lower.trans starts
  have beforeEnd : k<2484 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 874 876
    Rebate800OrdinaryScanReads872To874.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads874To876

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads876To878

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage877

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22513,.truncation 4⟩, ⟨27536,.truncation 2⟩, ⟨31461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25059,.truncation 3⟩, ⟨29784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22499,.truncation 4⟩, ⟨26916,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24764,.truncation 3⟩, ⟨24765,.neighbor⟩, ⟨24766,.truncation 3⟩, ⟨25059,.neighbor⟩, ⟨29392,.truncation 1⟩, ⟨29784,.neighbor⟩, ⟨30012,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22486,.truncation 4⟩, ⟨26916,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24761,.truncation 3⟩, ⟨24762,.neighbor⟩, ⟨24764,.truncation 3⟩, ⟨24765,.neighbor⟩, ⟨24766,.truncation 3⟩, ⟨25059,.neighbor⟩, ⟨29392,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22472,.truncation 4⟩, ⟨26916,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24737,.truncation 3⟩, ⟨24740,.neighbor⟩, ⟨24741,.truncation 3⟩, ⟨25059,.neighbor⟩, ⟨29392,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage877

namespace Stage878

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22520,.truncation 4⟩, ⟨27534,.truncation 2⟩, ⟨31460,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25056,.truncation 3⟩, ⟨29782,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22509,.truncation 4⟩, ⟨26913,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32260,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24761,.truncation 3⟩, ⟨24763,.neighbor⟩, ⟨24764,.truncation 3⟩, ⟨24765,.neighbor⟩, ⟨24766,.truncation 3⟩, ⟨25056,.neighbor⟩, ⟨29390,.truncation 1⟩, ⟨29782,.neighbor⟩, ⟨30011,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22497,.truncation 4⟩, ⟨26913,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33060,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24758,.truncation 3⟩, ⟨24759,.neighbor⟩, ⟨24761,.truncation 3⟩, ⟨25056,.neighbor⟩, ⟨29390,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22486,.truncation 4⟩, ⟨26913,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33860,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24731,.truncation 3⟩, ⟨24732,.neighbor⟩, ⟨24735,.truncation 3⟩, ⟨24736,.neighbor⟩, ⟨24737,.truncation 3⟩, ⟨25056,.neighbor⟩, ⟨29390,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage878

private def plans : List Plan := [⟨Stage877.overrides,Stage877.pieces⟩, ⟨Stage878.overrides,Stage878.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 878 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2477 (ordinaryHeadBands% 2477,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 876 Rebate800OrdinaryScanReads874To876.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 876<headSlot k) (high : headSlot k≤878) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 877 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 878 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 877=2477 by decide +kernel] at lower
  rw [show firstHeadScore 878=2478 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2477≤k := lower.trans starts
  have beforeEnd : k<2486 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 876 878
    Rebate800OrdinaryScanReads874To876.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads876To878

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads878To880

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage879

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22517,.truncation 4⟩, ⟨27531,.truncation 2⟩, ⟨31459,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25052,.truncation 3⟩, ⟨29780,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22505,.truncation 4⟩, ⟨26910,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32259,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24758,.truncation 3⟩, ⟨24760,.neighbor⟩, ⟨24761,.truncation 3⟩, ⟨25052,.neighbor⟩, ⟨29388,.truncation 1⟩, ⟨29780,.neighbor⟩, ⟨30010,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22493,.truncation 4⟩, ⟨26910,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33059,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24758,.truncation 3⟩, ⟨25052,.neighbor⟩, ⟨29388,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22482,.truncation 4⟩, ⟨26910,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33859,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24728,.truncation 3⟩, ⟨24729,.neighbor⟩, ⟨24730,.truncation 3⟩, ⟨24732,.neighbor⟩, ⟨24734,.truncation 3⟩, ⟨25052,.neighbor⟩, ⟨29388,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage879

namespace Stage880

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22510,.truncation 4⟩, ⟨27529,.truncation 2⟩, ⟨31458,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25049,.truncation 3⟩, ⟨29778,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22498,.truncation 4⟩, ⟨26907,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32258,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24756,.truncation 3⟩, ⟨25049,.neighbor⟩, ⟨29386,.truncation 1⟩, ⟨29778,.neighbor⟩, ⟨30008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22487,.truncation 4⟩, ⟨26907,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33058,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24756,.truncation 3⟩, ⟨25049,.neighbor⟩, ⟨29386,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22475,.truncation 4⟩, ⟨26907,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33858,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24727,.truncation 3⟩, ⟨24732,.neighbor⟩, ⟨24733,.truncation 3⟩, ⟨25049,.neighbor⟩, ⟨29386,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage880

private def plans : List Plan := [⟨Stage879.overrides,Stage879.pieces⟩, ⟨Stage880.overrides,Stage880.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 880 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2479 (ordinaryHeadBands% 2479,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 878 Rebate800OrdinaryScanReads876To878.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 878<headSlot k) (high : headSlot k≤880) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 879 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 880 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 879=2479 by decide +kernel] at lower
  rw [show firstHeadScore 880=2480 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2479≤k := lower.trans starts
  have beforeEnd : k<2488 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 878 880
    Rebate800OrdinaryScanReads876To878.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads878To880

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads880To882

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage881

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22503,.truncation 4⟩, ⟨27527,.truncation 2⟩, ⟨31457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25046,.truncation 3⟩, ⟨29776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22491,.truncation 4⟩, ⟨26904,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24753,.truncation 3⟩, ⟨24754,.neighbor⟩, ⟨24755,.truncation 3⟩, ⟨25046,.neighbor⟩, ⟨29384,.truncation 1⟩, ⟨29776,.neighbor⟩, ⟨30007,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22479,.truncation 4⟩, ⟨26904,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24752,.truncation 3⟩, ⟨24754,.neighbor⟩, ⟨24755,.truncation 3⟩, ⟨25046,.neighbor⟩, ⟨29384,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22467,.truncation 4⟩, ⟨26904,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24721,.truncation 3⟩, ⟨24722,.neighbor⟩, ⟨24725,.truncation 3⟩, ⟨25046,.neighbor⟩, ⟨29384,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage881

namespace Stage882

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22506,.truncation 4⟩, ⟨27524,.truncation 2⟩, ⟨31456,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25042,.truncation 3⟩, ⟨29774,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22495,.truncation 4⟩, ⟨26901,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32256,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24748,.truncation 3⟩, ⟨24749,.neighbor⟩, ⟨24752,.truncation 3⟩, ⟨24754,.neighbor⟩, ⟨24755,.truncation 3⟩, ⟨25042,.neighbor⟩, ⟨29382,.truncation 1⟩, ⟨29774,.neighbor⟩, ⟨30006,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22484,.truncation 4⟩, ⟨26901,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33056,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24748,.truncation 3⟩, ⟨24749,.neighbor⟩, ⟨24751,.truncation 3⟩, ⟨25042,.neighbor⟩, ⟨29382,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22472,.truncation 4⟩, ⟨26901,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33856,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24716,.truncation 3⟩, ⟨24719,.neighbor⟩, ⟨24720,.truncation 3⟩, ⟨25042,.neighbor⟩, ⟨29382,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage882

private def plans : List Plan := [⟨Stage881.overrides,Stage881.pieces⟩, ⟨Stage882.overrides,Stage882.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 882 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2481 (ordinaryHeadBands% 2481,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 880 Rebate800OrdinaryScanReads878To880.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 880<headSlot k) (high : headSlot k≤882) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 881 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 882 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 881=2481 by decide +kernel] at lower
  rw [show firstHeadScore 882=2482 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2481≤k := lower.trans starts
  have beforeEnd : k<2490 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 880 882
    Rebate800OrdinaryScanReads878To880.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads880To882

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads882To884

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage883

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22492,.truncation 4⟩, ⟨27522,.truncation 2⟩, ⟨31455,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25039,.truncation 3⟩, ⟨29772,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22479,.truncation 4⟩, ⟨26898,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32255,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24748,.truncation 3⟩, ⟨24749,.neighbor⟩, ⟨24750,.truncation 3⟩, ⟨25039,.neighbor⟩, ⟨29380,.truncation 1⟩, ⟨29772,.neighbor⟩, ⟨30004,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22466,.truncation 4⟩, ⟨26898,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33055,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24747,.truncation 3⟩, ⟨25040,.neighbor⟩, ⟨29380,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22453,.truncation 4⟩, ⟨26898,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33855,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24714,.truncation 3⟩, ⟨25040,.neighbor⟩, ⟨29380,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage883

namespace Stage884

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22498,.truncation 4⟩, ⟨27520,.truncation 2⟩, ⟨31454,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25036,.truncation 3⟩, ⟨29770,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22487,.truncation 4⟩, ⟨26895,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32254,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24746,.truncation 3⟩, ⟨25036,.neighbor⟩, ⟨29378,.truncation 1⟩, ⟨29770,.neighbor⟩, ⟨30003,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22476,.truncation 4⟩, ⟨26895,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33054,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24741,.truncation 3⟩, ⟨24742,.neighbor⟩, ⟨24745,.truncation 3⟩, ⟨25036,.neighbor⟩, ⟨29378,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22466,.truncation 4⟩, ⟨26895,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33854,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24710,.truncation 3⟩, ⟨25036,.neighbor⟩, ⟨29378,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage884

private def plans : List Plan := [⟨Stage883.overrides,Stage883.pieces⟩, ⟨Stage884.overrides,Stage884.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 884 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2483 (ordinaryHeadBands% 2483,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 882 Rebate800OrdinaryScanReads880To882.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 882<headSlot k) (high : headSlot k≤884) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 883 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 884 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 883=2483 by decide +kernel] at lower
  rw [show firstHeadScore 884=2484 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2483≤k := lower.trans starts
  have beforeEnd : k<2492 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 882 884
    Rebate800OrdinaryScanReads880To882.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads882To884

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads884To886

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage885

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22491,.truncation 4⟩, ⟨27517,.truncation 2⟩, ⟨31453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25032,.truncation 3⟩, ⟨29768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22479,.truncation 4⟩, ⟨26892,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24741,.truncation 3⟩, ⟨24744,.neighbor⟩, ⟨24745,.truncation 3⟩, ⟨25032,.neighbor⟩, ⟨29376,.truncation 1⟩, ⟨29768,.neighbor⟩, ⟨30002,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22468,.truncation 4⟩, ⟨26892,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24741,.truncation 3⟩, ⟨25032,.neighbor⟩, ⟨29376,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22457,.truncation 4⟩, ⟨26892,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24709,.truncation 3⟩, ⟨25032,.neighbor⟩, ⟨29376,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage885

namespace Stage886

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22475,.truncation 4⟩, ⟨27515,.truncation 2⟩, ⟨31452,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25029,.truncation 3⟩, ⟨29766,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22461,.truncation 4⟩, ⟨26889,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32252,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24737,.truncation 3⟩, ⟨24738,.neighbor⟩, ⟨24739,.truncation 3⟩, ⟨24740,.neighbor⟩, ⟨24741,.truncation 3⟩, ⟨25029,.neighbor⟩, ⟨29374,.truncation 1⟩, ⟨29766,.neighbor⟩, ⟨30000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22448,.truncation 4⟩, ⟨26889,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33052,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24737,.truncation 3⟩, ⟨24740,.neighbor⟩, ⟨24741,.truncation 3⟩, ⟨25029,.neighbor⟩, ⟨29374,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22434,.truncation 4⟩, ⟨26889,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33852,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24702,.truncation 3⟩, ⟨24703,.neighbor⟩, ⟨24704,.truncation 3⟩, ⟨24705,.neighbor⟩, ⟨24706,.truncation 3⟩, ⟨24707,.neighbor⟩, ⟨24708,.truncation 3⟩, ⟨25029,.neighbor⟩, ⟨29374,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage886

private def plans : List Plan := [⟨Stage885.overrides,Stage885.pieces⟩, ⟨Stage886.overrides,Stage886.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 886 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2485 (ordinaryHeadBands% 2485,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 884 Rebate800OrdinaryScanReads882To884.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 884<headSlot k) (high : headSlot k≤886) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 885 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 886 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 885=2485 by decide +kernel] at lower
  rw [show firstHeadScore 886=2486 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2485≤k := lower.trans starts
  have beforeEnd : k<2494 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 884 886
    Rebate800OrdinaryScanReads882To884.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads884To886

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads886To888

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage887

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22485,.truncation 4⟩, ⟨27513,.truncation 2⟩, ⟨31451,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25026,.truncation 3⟩, ⟨29764,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22475,.truncation 4⟩, ⟨26886,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32251,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24735,.truncation 3⟩, ⟨24736,.neighbor⟩, ⟨24737,.truncation 3⟩, ⟨24740,.neighbor⟩, ⟨24741,.truncation 3⟩, ⟨25026,.neighbor⟩, ⟨29372,.truncation 1⟩, ⟨29764,.neighbor⟩, ⟨29999,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22464,.truncation 4⟩, ⟨26886,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33051,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24731,.truncation 3⟩, ⟨24732,.neighbor⟩, ⟨24735,.truncation 3⟩, ⟨24736,.neighbor⟩, ⟨24737,.truncation 3⟩, ⟨25026,.neighbor⟩, ⟨29372,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22453,.truncation 4⟩, ⟨26886,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33851,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24700,.truncation 3⟩, ⟨25026,.neighbor⟩, ⟨29372,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage887

namespace Stage888

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22480,.truncation 4⟩, ⟨27510,.truncation 2⟩, ⟨31450,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25022,.truncation 3⟩, ⟨29762,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22468,.truncation 4⟩, ⟨26883,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32250,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24731,.truncation 3⟩, ⟨24732,.neighbor⟩, ⟨24734,.truncation 3⟩, ⟨25022,.neighbor⟩, ⟨29370,.truncation 1⟩, ⟨29762,.neighbor⟩, ⟨29998,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22458,.truncation 4⟩, ⟨26883,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33050,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24728,.truncation 3⟩, ⟨24729,.neighbor⟩, ⟨24730,.truncation 3⟩, ⟨24732,.neighbor⟩, ⟨24734,.truncation 3⟩, ⟨25022,.neighbor⟩, ⟨29370,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22446,.truncation 4⟩, ⟨26883,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33850,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24699,.truncation 3⟩, ⟨25022,.neighbor⟩, ⟨29370,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage888

private def plans : List Plan := [⟨Stage887.overrides,Stage887.pieces⟩, ⟨Stage888.overrides,Stage888.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 888 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2487 (ordinaryHeadBands% 2487,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 886 Rebate800OrdinaryScanReads884To886.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 886<headSlot k) (high : headSlot k≤888) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 887 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 888 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 887=2487 by decide +kernel] at lower
  rw [show firstHeadScore 888=2488 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2487≤k := lower.trans starts
  have beforeEnd : k<2496 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 886 888
    Rebate800OrdinaryScanReads884To886.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads886To888

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads888To890

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage889

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22473,.truncation 4⟩, ⟨27508,.truncation 2⟩, ⟨31449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25019,.truncation 3⟩, ⟨29760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22461,.truncation 4⟩, ⟨26880,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24728,.truncation 3⟩, ⟨24729,.neighbor⟩, ⟨24730,.truncation 3⟩, ⟨24732,.neighbor⟩, ⟨24733,.truncation 3⟩, ⟨25019,.neighbor⟩, ⟨29368,.truncation 1⟩, ⟨29760,.neighbor⟩, ⟨29996,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22449,.truncation 4⟩, ⟨26880,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24727,.truncation 3⟩, ⟨24732,.neighbor⟩, ⟨24733,.truncation 3⟩, ⟨25019,.neighbor⟩, ⟨29368,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22438,.truncation 4⟩, ⟨26880,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24689,.truncation 3⟩, ⟨24690,.neighbor⟩, ⟨24695,.truncation 3⟩, ⟨25019,.neighbor⟩, ⟨29368,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage889

namespace Stage890

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22459,.truncation 4⟩, ⟨27506,.truncation 2⟩, ⟨31448,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25016,.truncation 3⟩, ⟨29758,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22446,.truncation 4⟩, ⟨26877,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32248,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24727,.truncation 3⟩, ⟨24732,.neighbor⟩, ⟨24733,.truncation 3⟩, ⟨25016,.neighbor⟩, ⟨29366,.truncation 1⟩, ⟨29758,.neighbor⟩, ⟨29995,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22432,.truncation 4⟩, ⟨26877,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33048,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24721,.truncation 3⟩, ⟨24722,.neighbor⟩, ⟨24725,.truncation 3⟩, ⟨25016,.neighbor⟩, ⟨29366,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22419,.truncation 4⟩, ⟨26877,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33848,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24689,.truncation 3⟩, ⟨25016,.neighbor⟩, ⟨29366,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage890

private def plans : List Plan := [⟨Stage889.overrides,Stage889.pieces⟩, ⟨Stage890.overrides,Stage890.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 890 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2489 (ordinaryHeadBands% 2489,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 888 Rebate800OrdinaryScanReads886To888.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 888<headSlot k) (high : headSlot k≤890) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 889 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 890 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 889=2489 by decide +kernel] at lower
  rw [show firstHeadScore 890=2490 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2489≤k := lower.trans starts
  have beforeEnd : k<2498 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 888 890
    Rebate800OrdinaryScanReads886To888.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads888To890

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads890To892

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage891

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22461,.truncation 4⟩, ⟨27503,.truncation 2⟩, ⟨31447,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25012,.truncation 3⟩, ⟨29756,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22448,.truncation 4⟩, ⟨26874,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32247,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24721,.truncation 3⟩, ⟨24722,.neighbor⟩, ⟨24725,.truncation 3⟩, ⟨25012,.neighbor⟩, ⟨29364,.truncation 1⟩, ⟨29756,.neighbor⟩, ⟨29994,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22436,.truncation 4⟩, ⟨26874,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33047,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24717,.truncation 3⟩, ⟨24719,.neighbor⟩, ⟨24720,.truncation 3⟩, ⟨25012,.neighbor⟩, ⟨29364,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22424,.truncation 4⟩, ⟨26874,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33847,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24686,.truncation 3⟩, ⟨25012,.neighbor⟩, ⟨29364,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage891

namespace Stage892

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22460,.truncation 4⟩, ⟨27501,.truncation 2⟩, ⟨31446,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25009,.truncation 3⟩, ⟨29754,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22448,.truncation 4⟩, ⟨26871,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32246,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24716,.truncation 3⟩, ⟨24719,.neighbor⟩, ⟨24720,.truncation 3⟩, ⟨25009,.neighbor⟩, ⟨29362,.truncation 1⟩, ⟨29754,.neighbor⟩, ⟨29992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22437,.truncation 4⟩, ⟨26871,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33046,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24714,.truncation 3⟩, ⟨25009,.neighbor⟩, ⟨29362,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22426,.truncation 4⟩, ⟨26871,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33846,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24683,.truncation 3⟩, ⟨24685,.neighbor⟩, ⟨24686,.truncation 3⟩, ⟨25009,.neighbor⟩, ⟨29362,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage892

private def plans : List Plan := [⟨Stage891.overrides,Stage891.pieces⟩, ⟨Stage892.overrides,Stage892.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 892 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2491 (ordinaryHeadBands% 2491,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 890 Rebate800OrdinaryScanReads888To890.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 890<headSlot k) (high : headSlot k≤892) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 891 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 892 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 891=2491 by decide +kernel] at lower
  rw [show firstHeadScore 892=2492 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2491≤k := lower.trans starts
  have beforeEnd : k<2500 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 890 892
    Rebate800OrdinaryScanReads888To890.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads890To892

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads892To894

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage893

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22452,.truncation 4⟩, ⟨27499,.truncation 2⟩, ⟨31445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25006,.truncation 3⟩, ⟨29752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22439,.truncation 4⟩, ⟨26868,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24714,.truncation 3⟩, ⟨25006,.neighbor⟩, ⟨29360,.truncation 1⟩, ⟨29752,.neighbor⟩, ⟨29991,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22427,.truncation 4⟩, ⟨26868,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24712,.truncation 3⟩, ⟨25006,.neighbor⟩, ⟨29360,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22415,.truncation 4⟩, ⟨26868,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24678,.truncation 3⟩, ⟨24679,.neighbor⟩, ⟨24680,.truncation 3⟩, ⟨24681,.neighbor⟩, ⟨24682,.truncation 3⟩, ⟨25006,.neighbor⟩, ⟨29360,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage893

namespace Stage894

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22449,.truncation 4⟩, ⟨27496,.truncation 2⟩, ⟨31444,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25002,.truncation 3⟩, ⟨29750,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22437,.truncation 4⟩, ⟨26865,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32244,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24710,.truncation 3⟩, ⟨24711,.neighbor⟩, ⟨24712,.truncation 3⟩, ⟨25002,.neighbor⟩, ⟨29358,.truncation 1⟩, ⟨29750,.neighbor⟩, ⟨29990,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22425,.truncation 4⟩, ⟨26865,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33044,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24709,.truncation 3⟩, ⟨25002,.neighbor⟩, ⟨29358,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22413,.truncation 4⟩, ⟨26865,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33844,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24677,.truncation 3⟩, ⟨24679,.neighbor⟩, ⟨24680,.truncation 3⟩, ⟨25002,.neighbor⟩, ⟨29358,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage894

private def plans : List Plan := [⟨Stage893.overrides,Stage893.pieces⟩, ⟨Stage894.overrides,Stage894.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 894 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2493 (ordinaryHeadBands% 2493,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 892 Rebate800OrdinaryScanReads890To892.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 892<headSlot k) (high : headSlot k≤894) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 893 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 894 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 893=2493 by decide +kernel] at lower
  rw [show firstHeadScore 894=2494 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2493≤k := lower.trans starts
  have beforeEnd : k<2502 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 892 894
    Rebate800OrdinaryScanReads890To892.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads892To894

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads894To896

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage895

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22443,.truncation 4⟩, ⟨27494,.truncation 2⟩, ⟨31443,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24999,.truncation 3⟩, ⟨29748,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22431,.truncation 4⟩, ⟨26862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32243,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24709,.truncation 3⟩, ⟨24999,.neighbor⟩, ⟨29356,.truncation 1⟩, ⟨29748,.neighbor⟩, ⟨29988,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22419,.truncation 4⟩, ⟨26862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33043,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24706,.truncation 3⟩, ⟨24707,.neighbor⟩, ⟨24708,.truncation 3⟩, ⟨24999,.neighbor⟩, ⟨29356,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22407,.truncation 4⟩, ⟨26862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33843,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24671,.truncation 3⟩, ⟨24672,.neighbor⟩, ⟨24673,.truncation 3⟩, ⟨24674,.neighbor⟩, ⟨24676,.truncation 3⟩, ⟨24999,.neighbor⟩, ⟨29356,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage895

namespace Stage896

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22439,.truncation 4⟩, ⟨27492,.truncation 2⟩, ⟨31442,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24996,.truncation 3⟩, ⟨29746,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22426,.truncation 4⟩, ⟨26859,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32242,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24702,.truncation 3⟩, ⟨24703,.neighbor⟩, ⟨24704,.truncation 3⟩, ⟨24705,.neighbor⟩, ⟨24706,.truncation 3⟩, ⟨24707,.neighbor⟩, ⟨24708,.truncation 3⟩, ⟨24996,.neighbor⟩, ⟨29354,.truncation 1⟩, ⟨29746,.neighbor⟩, ⟨29987,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22414,.truncation 4⟩, ⟨26859,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33042,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24702,.truncation 3⟩, ⟨24703,.neighbor⟩, ⟨24704,.truncation 3⟩, ⟨24705,.neighbor⟩, ⟨24706,.truncation 3⟩, ⟨24707,.neighbor⟩, ⟨24708,.truncation 3⟩, ⟨24996,.neighbor⟩, ⟨29354,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22402,.truncation 4⟩, ⟨26859,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33842,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24670,.truncation 3⟩, ⟨24996,.neighbor⟩, ⟨29354,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage896

private def plans : List Plan := [⟨Stage895.overrides,Stage895.pieces⟩, ⟨Stage896.overrides,Stage896.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 896 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2495 (ordinaryHeadBands% 2495,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 894 Rebate800OrdinaryScanReads892To894.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 894<headSlot k) (high : headSlot k≤896) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 895 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 896 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 895=2495 by decide +kernel] at lower
  rw [show firstHeadScore 896=2496 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2495≤k := lower.trans starts
  have beforeEnd : k<2504 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 894 896
    Rebate800OrdinaryScanReads892To894.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads894To896

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads896To898

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage897

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22420,.truncation 4⟩, ⟨27489,.truncation 2⟩, ⟨31441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24992,.truncation 3⟩, ⟨29744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22405,.truncation 4⟩, ⟨26856,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24702,.truncation 3⟩, ⟨24703,.neighbor⟩, ⟨24704,.truncation 3⟩, ⟨24705,.neighbor⟩, ⟨24706,.truncation 3⟩, ⟨24992,.neighbor⟩, ⟨29352,.truncation 1⟩, ⟨29744,.neighbor⟩, ⟨29986,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22390,.truncation 4⟩, ⟨26856,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24700,.truncation 3⟩, ⟨24992,.neighbor⟩, ⟨29352,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22375,.truncation 4⟩, ⟨26856,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24668,.truncation 3⟩, ⟨24669,.neighbor⟩, ⟨24670,.truncation 3⟩, ⟨24992,.neighbor⟩, ⟨29352,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage897

namespace Stage898

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22431,.truncation 4⟩, ⟨27487,.truncation 2⟩, ⟨31440,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24989,.truncation 3⟩, ⟨29742,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22419,.truncation 4⟩, ⟨26853,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32240,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24699,.truncation 3⟩, ⟨24989,.neighbor⟩, ⟨29350,.truncation 1⟩, ⟨29742,.neighbor⟩, ⟨29984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22406,.truncation 4⟩, ⟨26853,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33040,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24698,.truncation 3⟩, ⟨24989,.neighbor⟩, ⟨29350,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22394,.truncation 4⟩, ⟨26853,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33840,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24662,.truncation 3⟩, ⟨24663,.neighbor⟩, ⟨24668,.truncation 3⟩, ⟨24669,.neighbor⟩, ⟨24670,.truncation 3⟩, ⟨24989,.neighbor⟩, ⟨29350,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage898

private def plans : List Plan := [⟨Stage897.overrides,Stage897.pieces⟩, ⟨Stage898.overrides,Stage898.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 898 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2497 (ordinaryHeadBands% 2497,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 896 Rebate800OrdinaryScanReads894To896.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 896<headSlot k) (high : headSlot k≤898) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 897 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 898 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 897=2497 by decide +kernel] at lower
  rw [show firstHeadScore 898=2498 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2497≤k := lower.trans starts
  have beforeEnd : k<2506 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 896 898
    Rebate800OrdinaryScanReads894To896.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads896To898

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads898To900

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage899

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22423,.truncation 4⟩, ⟨27485,.truncation 2⟩, ⟨31439,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24986,.truncation 3⟩, ⟨29740,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22410,.truncation 4⟩, ⟨26850,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32239,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24698,.truncation 3⟩, ⟨24986,.neighbor⟩, ⟨29348,.truncation 1⟩, ⟨29740,.neighbor⟩, ⟨29983,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22397,.truncation 4⟩, ⟨26850,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33039,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24689,.truncation 3⟩, ⟨24690,.neighbor⟩, ⟨24695,.truncation 3⟩, ⟨24986,.neighbor⟩, ⟨29348,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22385,.truncation 4⟩, ⟨26850,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33839,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24662,.truncation 3⟩, ⟨24663,.neighbor⟩, ⟨24667,.truncation 3⟩, ⟨24986,.neighbor⟩, ⟨29348,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage899

namespace Stage900

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22419,.truncation 4⟩, ⟨27482,.truncation 2⟩, ⟨31438,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24982,.truncation 3⟩, ⟨29738,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22406,.truncation 4⟩, ⟨26847,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32238,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24689,.truncation 3⟩, ⟨24690,.neighbor⟩, ⟨24695,.truncation 3⟩, ⟨24982,.neighbor⟩, ⟨29346,.truncation 1⟩, ⟨29738,.neighbor⟩, ⟨29982,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22393,.truncation 4⟩, ⟨26847,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33038,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24689,.truncation 3⟩, ⟨24982,.neighbor⟩, ⟨29346,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22381,.truncation 4⟩, ⟨26847,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33838,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24655,.truncation 3⟩, ⟨24656,.neighbor⟩, ⟨24658,.truncation 3⟩, ⟨24661,.neighbor⟩, ⟨24662,.truncation 3⟩, ⟨24665,.neighbor⟩, ⟨24666,.truncation 3⟩, ⟨24982,.neighbor⟩, ⟨29346,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage900

private def plans : List Plan := [⟨Stage899.overrides,Stage899.pieces⟩, ⟨Stage900.overrides,Stage900.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 900 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2499 (ordinaryHeadBands% 2499,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 898 Rebate800OrdinaryScanReads896To898.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 898<headSlot k) (high : headSlot k≤900) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 899 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 900 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 899=2499 by decide +kernel] at lower
  rw [show firstHeadScore 900=2500 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2499≤k := lower.trans starts
  have beforeEnd : k<2508 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 898 900
    Rebate800OrdinaryScanReads896To898.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads898To900

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads900To902

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage901

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22427,.truncation 4⟩, ⟨27480,.truncation 2⟩, ⟨31437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24979,.truncation 3⟩, ⟨29736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22416,.truncation 4⟩, ⟨26844,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24686,.truncation 3⟩, ⟨24687,.neighbor⟩, ⟨24689,.truncation 3⟩, ⟨24979,.neighbor⟩, ⟨29344,.truncation 1⟩, ⟨29736,.neighbor⟩, ⟨29980,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22406,.truncation 4⟩, ⟨26844,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24684,.truncation 3⟩, ⟨24685,.neighbor⟩, ⟨24686,.truncation 3⟩, ⟨24979,.neighbor⟩, ⟨29344,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22395,.truncation 4⟩, ⟨26844,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24655,.truncation 3⟩, ⟨24656,.neighbor⟩, ⟨24658,.truncation 3⟩, ⟨24979,.neighbor⟩, ⟨29344,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage901

namespace Stage902

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22416,.truncation 4⟩, ⟨27478,.truncation 2⟩, ⟨31436,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24976,.truncation 3⟩, ⟨29734,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22404,.truncation 4⟩, ⟨26841,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32236,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24684,.truncation 3⟩, ⟨24685,.neighbor⟩, ⟨24686,.truncation 3⟩, ⟨24976,.neighbor⟩, ⟨29342,.truncation 1⟩, ⟨29734,.neighbor⟩, ⟨29979,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22392,.truncation 4⟩, ⟨26841,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33036,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24683,.truncation 3⟩, ⟨24685,.neighbor⟩, ⟨24686,.truncation 3⟩, ⟨24976,.neighbor⟩, ⟨29342,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22381,.truncation 4⟩, ⟨26841,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33836,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24654,.truncation 3⟩, ⟨24976,.neighbor⟩, ⟨29342,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage902

private def plans : List Plan := [⟨Stage901.overrides,Stage901.pieces⟩, ⟨Stage902.overrides,Stage902.pieces⟩]

def packed := Rebate800OrdinaryBoundary902.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2501 (ordinaryHeadBands% 2501,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 900 Rebate800OrdinaryScanReads898To900.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 900<headSlot k) (high : headSlot k≤902) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 901 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 902 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 901=2501 by decide +kernel] at lower
  rw [show firstHeadScore 902=2502 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2501≤k := lower.trans starts
  have beforeEnd : k<2510 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 900 902
    Rebate800OrdinaryScanReads898To900.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads900To902

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch870To902

theorem certified : Rebate800StageReads.CertifiedBlock 25000 870 902 Rebate800OrdinaryBoundary870.packed Rebate800OrdinaryBoundary902.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads870To872.block).append Rebate800OrdinaryScanReads872To874.block).append Rebate800OrdinaryScanReads874To876.block).append Rebate800OrdinaryScanReads876To878.block).append Rebate800OrdinaryScanReads878To880.block).append Rebate800OrdinaryScanReads880To882.block).append Rebate800OrdinaryScanReads882To884.block).append Rebate800OrdinaryScanReads884To886.block).append Rebate800OrdinaryScanReads886To888.block).append Rebate800OrdinaryScanReads888To890.block).append Rebate800OrdinaryScanReads890To892.block).append Rebate800OrdinaryScanReads892To894.block).append Rebate800OrdinaryScanReads894To896.block).append Rebate800OrdinaryScanReads896To898.block).append Rebate800OrdinaryScanReads898To900.block).append Rebate800OrdinaryScanReads900To902.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch870To902
