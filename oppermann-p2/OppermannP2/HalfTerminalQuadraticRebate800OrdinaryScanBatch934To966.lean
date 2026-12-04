import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary934
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary966

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads934To936

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage935

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22257,.truncation 4⟩, ⟨27401,.truncation 2⟩, ⟨31403,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24866,.truncation 3⟩, ⟨29668,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22241,.truncation 4⟩, ⟨26743,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32203,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24583,.truncation 3⟩, ⟨24584,.neighbor⟩, ⟨24585,.truncation 3⟩, ⟨24586,.neighbor⟩, ⟨24587,.truncation 3⟩, ⟨24866,.neighbor⟩, ⟨29277,.truncation 1⟩, ⟨29668,.neighbor⟩, ⟨29935,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22227,.truncation 4⟩, ⟨26743,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33003,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24583,.truncation 3⟩, ⟨24866,.neighbor⟩, ⟨29277,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22212,.truncation 4⟩, ⟨26743,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33803,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24545,.truncation 3⟩, ⟨24546,.neighbor⟩, ⟨24547,.truncation 3⟩, ⟨24866,.neighbor⟩, ⟨29277,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage935

namespace Stage936

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22264,.truncation 4⟩, ⟨27398,.truncation 2⟩, ⟨31402,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24862,.truncation 3⟩, ⟨29666,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22251,.truncation 4⟩, ⟨26740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32202,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24582,.truncation 3⟩, ⟨24862,.neighbor⟩, ⟨29275,.truncation 1⟩, ⟨29666,.neighbor⟩, ⟨29934,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22238,.truncation 4⟩, ⟨26740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33002,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24580,.truncation 3⟩, ⟨24581,.neighbor⟩, ⟨24582,.truncation 3⟩, ⟨24862,.neighbor⟩, ⟨29275,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22226,.truncation 4⟩, ⟨26740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33802,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24539,.truncation 3⟩, ⟨24541,.neighbor⟩, ⟨24543,.truncation 3⟩, ⟨24544,.neighbor⟩, ⟨24545,.truncation 3⟩, ⟨24862,.neighbor⟩, ⟨29275,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage936

private def plans : List Plan := [⟨Stage935.overrides,Stage935.pieces⟩, ⟨Stage936.overrides,Stage936.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 936 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2535 (ordinaryHeadBands% 2535,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 934 Rebate800OrdinaryBoundary934.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 934<headSlot k) (high : headSlot k≤936) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 935 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 936 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 935=2535 by decide +kernel] at lower
  rw [show firstHeadScore 936=2536 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2535≤k := lower.trans starts
  have beforeEnd : k<2544 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 934 936
    Rebate800OrdinaryBoundary934.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads934To936

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads936To938

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage937

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22267,.truncation 4⟩, ⟨27396,.truncation 2⟩, ⟨31401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24859,.truncation 3⟩, ⟨29664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22255,.truncation 4⟩, ⟨26737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24580,.truncation 3⟩, ⟨24581,.neighbor⟩, ⟨24582,.truncation 3⟩, ⟨24859,.neighbor⟩, ⟨29273,.truncation 1⟩, ⟨29664,.neighbor⟩, ⟨29932,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22244,.truncation 4⟩, ⟨26737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24575,.truncation 3⟩, ⟨24576,.neighbor⟩, ⟨24577,.truncation 3⟩, ⟨24859,.neighbor⟩, ⟨29273,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22233,.truncation 4⟩, ⟨26737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24535,.truncation 3⟩, ⟨24536,.neighbor⟩, ⟨24537,.truncation 3⟩, ⟨24538,.neighbor⟩, ⟨24539,.truncation 3⟩, ⟨24859,.neighbor⟩, ⟨29273,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage937

namespace Stage938

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22250,.truncation 4⟩, ⟨27394,.truncation 2⟩, ⟨31400,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24856,.truncation 3⟩, ⟨29662,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22237,.truncation 4⟩, ⟨26734,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32200,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24575,.truncation 3⟩, ⟨24856,.neighbor⟩, ⟨29271,.truncation 1⟩, ⟨29662,.neighbor⟩, ⟨29931,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22224,.truncation 4⟩, ⟨26734,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33000,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24571,.truncation 3⟩, ⟨24573,.neighbor⟩, ⟨24574,.truncation 3⟩, ⟨24856,.neighbor⟩, ⟨29271,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22210,.truncation 4⟩, ⟨26734,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33800,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24534,.truncation 3⟩, ⟨24536,.neighbor⟩, ⟨24537,.truncation 3⟩, ⟨24538,.neighbor⟩, ⟨24539,.truncation 3⟩, ⟨24856,.neighbor⟩, ⟨29271,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage938

private def plans : List Plan := [⟨Stage937.overrides,Stage937.pieces⟩, ⟨Stage938.overrides,Stage938.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 938 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2537 (ordinaryHeadBands% 2537,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 936 Rebate800OrdinaryScanReads934To936.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 936<headSlot k) (high : headSlot k≤938) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 937 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 938 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 937=2537 by decide +kernel] at lower
  rw [show firstHeadScore 938=2538 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2537≤k := lower.trans starts
  have beforeEnd : k<2546 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 936 938
    Rebate800OrdinaryScanReads934To936.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads936To938

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads938To940

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage939

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22251,.truncation 4⟩, ⟨27391,.truncation 2⟩, ⟨31399,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24852,.truncation 3⟩, ⟨29660,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22239,.truncation 4⟩, ⟨26731,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32199,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24570,.truncation 3⟩, ⟨24573,.neighbor⟩, ⟨24574,.truncation 3⟩, ⟨24852,.neighbor⟩, ⟨29269,.truncation 1⟩, ⟨29660,.neighbor⟩, ⟨29930,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22226,.truncation 4⟩, ⟨26731,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32999,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24570,.truncation 3⟩, ⟨24852,.neighbor⟩, ⟨29269,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22214,.truncation 4⟩, ⟨26731,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33799,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24528,.truncation 3⟩, ⟨24529,.neighbor⟩, ⟨24530,.truncation 3⟩, ⟨24533,.neighbor⟩, ⟨24534,.truncation 3⟩, ⟨24852,.neighbor⟩, ⟨29269,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage939

namespace Stage940

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22238,.truncation 4⟩, ⟨27389,.truncation 2⟩, ⟨31398,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24849,.truncation 3⟩, ⟨29658,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22223,.truncation 4⟩, ⟨26728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32198,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24566,.truncation 3⟩, ⟨24567,.neighbor⟩, ⟨24570,.truncation 3⟩, ⟨24849,.neighbor⟩, ⟨29267,.truncation 1⟩, ⟨29658,.neighbor⟩, ⟨29928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22209,.truncation 4⟩, ⟨26728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32998,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24562,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨24565,.truncation 3⟩, ⟨24568,.neighbor⟩, ⟨24569,.truncation 3⟩, ⟨24849,.neighbor⟩, ⟨29267,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22195,.truncation 4⟩, ⟨26728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33798,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24528,.truncation 3⟩, ⟨24849,.neighbor⟩, ⟨29267,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage940

private def plans : List Plan := [⟨Stage939.overrides,Stage939.pieces⟩, ⟨Stage940.overrides,Stage940.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 940 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2539 (ordinaryHeadBands% 2539,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 938 Rebate800OrdinaryScanReads936To938.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 938<headSlot k) (high : headSlot k≤940) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 939 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 940 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 939=2539 by decide +kernel] at lower
  rw [show firstHeadScore 940=2540 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2539≤k := lower.trans starts
  have beforeEnd : k<2548 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 938 940
    Rebate800OrdinaryScanReads936To938.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads938To940

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads940To942

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage941

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22242,.truncation 4⟩, ⟨27387,.truncation 2⟩, ⟨31397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24846,.truncation 3⟩, ⟨29656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22229,.truncation 4⟩, ⟨26725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24562,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨24565,.truncation 3⟩, ⟨24568,.neighbor⟩, ⟨24569,.truncation 3⟩, ⟨24846,.neighbor⟩, ⟨29265,.truncation 1⟩, ⟨29656,.neighbor⟩, ⟨29927,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22217,.truncation 4⟩, ⟨26725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24562,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨24565,.truncation 3⟩, ⟨24846,.neighbor⟩, ⟨29265,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22204,.truncation 4⟩, ⟨26725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24526,.truncation 3⟩, ⟨24846,.neighbor⟩, ⟨29265,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage941

namespace Stage942

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22234,.truncation 4⟩, ⟨27384,.truncation 2⟩, ⟨31396,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24842,.truncation 3⟩, ⟨29654,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22220,.truncation 4⟩, ⟨26722,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32196,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24562,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨24564,.truncation 3⟩, ⟨24842,.neighbor⟩, ⟨29263,.truncation 1⟩, ⟨29654,.neighbor⟩, ⟨29926,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22207,.truncation 4⟩, ⟨26722,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32996,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24562,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨24564,.truncation 3⟩, ⟨24842,.neighbor⟩, ⟨29263,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22194,.truncation 4⟩, ⟨26722,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33796,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24520,.truncation 3⟩, ⟨24521,.neighbor⟩, ⟨24524,.truncation 3⟩, ⟨24842,.neighbor⟩, ⟨29263,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage942

private def plans : List Plan := [⟨Stage941.overrides,Stage941.pieces⟩, ⟨Stage942.overrides,Stage942.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 942 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2541 (ordinaryHeadBands% 2541,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 940 Rebate800OrdinaryScanReads938To940.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 940<headSlot k) (high : headSlot k≤942) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 941 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 942 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 941=2541 by decide +kernel] at lower
  rw [show firstHeadScore 942=2542 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2541≤k := lower.trans starts
  have beforeEnd : k<2550 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 940 942
    Rebate800OrdinaryScanReads938To940.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads940To942

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads942To944

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage943

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22226,.truncation 4⟩, ⟨27382,.truncation 2⟩, ⟨31395,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24839,.truncation 3⟩, ⟨29652,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22212,.truncation 4⟩, ⟨26719,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32195,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24560,.truncation 3⟩, ⟨24561,.neighbor⟩, ⟨24562,.truncation 3⟩, ⟨24839,.neighbor⟩, ⟨29261,.truncation 1⟩, ⟨29652,.neighbor⟩, ⟨29924,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22199,.truncation 4⟩, ⟨26719,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32995,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24555,.truncation 3⟩, ⟨24557,.neighbor⟩, ⟨24558,.truncation 3⟩, ⟨24559,.neighbor⟩, ⟨24560,.truncation 3⟩, ⟨24561,.neighbor⟩, ⟨24562,.truncation 3⟩, ⟨24839,.neighbor⟩, ⟨29261,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22185,.truncation 4⟩, ⟨26719,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33795,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24516,.truncation 3⟩, ⟨24517,.neighbor⟩, ⟨24520,.truncation 3⟩, ⟨24522,.neighbor⟩, ⟨24523,.truncation 3⟩, ⟨24839,.neighbor⟩, ⟨29261,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage943

namespace Stage944

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22222,.truncation 4⟩, ⟨27380,.truncation 2⟩, ⟨31394,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24836,.truncation 3⟩, ⟨29650,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22208,.truncation 4⟩, ⟨26716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32194,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24555,.truncation 3⟩, ⟨24559,.neighbor⟩, ⟨24560,.truncation 3⟩, ⟨24561,.neighbor⟩, ⟨24562,.truncation 3⟩, ⟨24836,.neighbor⟩, ⟨29259,.truncation 1⟩, ⟨29650,.neighbor⟩, ⟨29923,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22194,.truncation 4⟩, ⟨26716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32994,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24555,.truncation 3⟩, ⟨24836,.neighbor⟩, ⟨29259,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22180,.truncation 4⟩, ⟨26716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33794,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24516,.truncation 3⟩, ⟨24836,.neighbor⟩, ⟨29259,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage944

private def plans : List Plan := [⟨Stage943.overrides,Stage943.pieces⟩, ⟨Stage944.overrides,Stage944.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 944 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2543 (ordinaryHeadBands% 2543,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 942 Rebate800OrdinaryScanReads940To942.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 942<headSlot k) (high : headSlot k≤944) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 943 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 944 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 943=2543 by decide +kernel] at lower
  rw [show firstHeadScore 944=2544 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2543≤k := lower.trans starts
  have beforeEnd : k<2552 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 942 944
    Rebate800OrdinaryScanReads940To942.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads942To944

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads944To946

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage945

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22227,.truncation 4⟩, ⟨27377,.truncation 2⟩, ⟨31393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24832,.truncation 3⟩, ⟨29648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22215,.truncation 4⟩, ⟨26713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24547,.truncation 3⟩, ⟨24548,.neighbor⟩, ⟨24554,.truncation 3⟩, ⟨24832,.neighbor⟩, ⟨29257,.truncation 1⟩, ⟨29648,.neighbor⟩, ⟨29922,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22203,.truncation 4⟩, ⟨26713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24547,.truncation 3⟩, ⟨24548,.neighbor⟩, ⟨24549,.truncation 3⟩, ⟨24551,.neighbor⟩, ⟨24554,.truncation 3⟩, ⟨24832,.neighbor⟩, ⟨29257,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22191,.truncation 4⟩, ⟨26713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24514,.truncation 3⟩, ⟨24832,.neighbor⟩, ⟨29257,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage945

namespace Stage946

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22222,.truncation 4⟩, ⟨27375,.truncation 2⟩, ⟨31392,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24829,.truncation 3⟩, ⟨29646,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22209,.truncation 4⟩, ⟨26710,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32192,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24547,.truncation 3⟩, ⟨24548,.neighbor⟩, ⟨24549,.truncation 3⟩, ⟨24551,.neighbor⟩, ⟨24554,.truncation 3⟩, ⟨24829,.neighbor⟩, ⟨29255,.truncation 1⟩, ⟨29646,.neighbor⟩, ⟨29920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22197,.truncation 4⟩, ⟨26710,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32992,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24545,.truncation 3⟩, ⟨24546,.neighbor⟩, ⟨24547,.truncation 3⟩, ⟨24829,.neighbor⟩, ⟨29255,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22185,.truncation 4⟩, ⟨26710,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33792,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24509,.truncation 3⟩, ⟨24512,.neighbor⟩, ⟨24514,.truncation 3⟩, ⟨24829,.neighbor⟩, ⟨29255,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage946

private def plans : List Plan := [⟨Stage945.overrides,Stage945.pieces⟩, ⟨Stage946.overrides,Stage946.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 946 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2545 (ordinaryHeadBands% 2545,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 944 Rebate800OrdinaryScanReads942To944.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 944<headSlot k) (high : headSlot k≤946) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 945 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 946 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 945=2545 by decide +kernel] at lower
  rw [show firstHeadScore 946=2546 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2545≤k := lower.trans starts
  have beforeEnd : k<2554 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 944 946
    Rebate800OrdinaryScanReads942To944.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads944To946

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads946To948

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage947

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22210,.truncation 4⟩, ⟨27373,.truncation 2⟩, ⟨31391,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24826,.truncation 3⟩, ⟨29644,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22196,.truncation 4⟩, ⟨26707,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32191,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24545,.truncation 3⟩, ⟨24546,.neighbor⟩, ⟨24547,.truncation 3⟩, ⟨24826,.neighbor⟩, ⟨29253,.truncation 1⟩, ⟨29644,.neighbor⟩, ⟨29919,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22182,.truncation 4⟩, ⟨26707,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32991,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24540,.truncation 3⟩, ⟨24541,.neighbor⟩, ⟨24543,.truncation 3⟩, ⟨24544,.neighbor⟩, ⟨24545,.truncation 3⟩, ⟨24826,.neighbor⟩, ⟨29253,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22169,.truncation 4⟩, ⟨26707,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33791,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24505,.truncation 3⟩, ⟨24506,.neighbor⟩, ⟨24507,.truncation 3⟩, ⟨24826,.neighbor⟩, ⟨29253,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage947

namespace Stage948

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22201,.truncation 4⟩, ⟨27370,.truncation 2⟩, ⟨31390,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24822,.truncation 3⟩, ⟨29642,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22186,.truncation 4⟩, ⟨26704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32190,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24540,.truncation 3⟩, ⟨24541,.neighbor⟩, ⟨24543,.truncation 3⟩, ⟨24544,.neighbor⟩, ⟨24545,.truncation 3⟩, ⟨24822,.neighbor⟩, ⟨29251,.truncation 1⟩, ⟨29642,.neighbor⟩, ⟨29918,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22172,.truncation 4⟩, ⟨26704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32990,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24539,.truncation 3⟩, ⟨24541,.neighbor⟩, ⟨24542,.truncation 3⟩, ⟨24822,.neighbor⟩, ⟨29251,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22157,.truncation 4⟩, ⟨26704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33790,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24505,.truncation 3⟩, ⟨24822,.neighbor⟩, ⟨29251,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage948

private def plans : List Plan := [⟨Stage947.overrides,Stage947.pieces⟩, ⟨Stage948.overrides,Stage948.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 948 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2547 (ordinaryHeadBands% 2547,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 946 Rebate800OrdinaryScanReads944To946.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 946<headSlot k) (high : headSlot k≤948) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 947 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 948 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 947=2547 by decide +kernel] at lower
  rw [show firstHeadScore 948=2548 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2547≤k := lower.trans starts
  have beforeEnd : k<2556 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 946 948
    Rebate800OrdinaryScanReads944To946.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads946To948

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads948To950

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage949

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22201,.truncation 4⟩, ⟨27368,.truncation 2⟩, ⟨31389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24819,.truncation 3⟩, ⟨29640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22187,.truncation 4⟩, ⟨26701,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24539,.truncation 3⟩, ⟨24819,.neighbor⟩, ⟨29249,.truncation 1⟩, ⟨29640,.neighbor⟩, ⟨29916,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22174,.truncation 4⟩, ⟨26701,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24535,.truncation 3⟩, ⟨24536,.neighbor⟩, ⟨24537,.truncation 3⟩, ⟨24538,.neighbor⟩, ⟨24539,.truncation 3⟩, ⟨24819,.neighbor⟩, ⟨29249,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22160,.truncation 4⟩, ⟨26701,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24499,.truncation 3⟩, ⟨24500,.neighbor⟩, ⟨24503,.truncation 3⟩, ⟨24819,.neighbor⟩, ⟨29249,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage949

namespace Stage950

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22200,.truncation 4⟩, ⟨27366,.truncation 2⟩, ⟨31388,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24816,.truncation 3⟩, ⟨29638,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22187,.truncation 4⟩, ⟨26698,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32188,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24535,.truncation 3⟩, ⟨24536,.neighbor⟩, ⟨24537,.truncation 3⟩, ⟨24538,.neighbor⟩, ⟨24539,.truncation 3⟩, ⟨24816,.neighbor⟩, ⟨29247,.truncation 1⟩, ⟨29638,.neighbor⟩, ⟨29915,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22174,.truncation 4⟩, ⟨26698,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32988,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24528,.truncation 3⟩, ⟨24529,.neighbor⟩, ⟨24532,.truncation 3⟩, ⟨24533,.neighbor⟩, ⟨24534,.truncation 3⟩, ⟨24536,.neighbor⟩, ⟨24537,.truncation 3⟩, ⟨24816,.neighbor⟩, ⟨29247,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22161,.truncation 4⟩, ⟨26698,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33788,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24495,.truncation 3⟩, ⟨24496,.neighbor⟩, ⟨24499,.truncation 3⟩, ⟨24500,.neighbor⟩, ⟨24501,.truncation 3⟩, ⟨24816,.neighbor⟩, ⟨29247,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage950

private def plans : List Plan := [⟨Stage949.overrides,Stage949.pieces⟩, ⟨Stage950.overrides,Stage950.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 950 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2549 (ordinaryHeadBands% 2549,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 948 Rebate800OrdinaryScanReads946To948.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 948<headSlot k) (high : headSlot k≤950) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 949 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 950 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 949=2549 by decide +kernel] at lower
  rw [show firstHeadScore 950=2550 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2549≤k := lower.trans starts
  have beforeEnd : k<2558 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 948 950
    Rebate800OrdinaryScanReads946To948.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads948To950

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads950To952

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage951

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22199,.truncation 4⟩, ⟨27363,.truncation 2⟩, ⟨31387,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24813,.truncation 3⟩, ⟨29636,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22186,.truncation 4⟩, ⟨26695,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32187,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24528,.truncation 3⟩, ⟨24529,.neighbor⟩, ⟨24532,.truncation 3⟩, ⟨24533,.neighbor⟩, ⟨24534,.truncation 3⟩, ⟨24813,.neighbor⟩, ⟨29245,.truncation 1⟩, ⟨29636,.neighbor⟩, ⟨29914,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22173,.truncation 4⟩, ⟨26695,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32987,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24528,.truncation 3⟩, ⟨24813,.neighbor⟩, ⟨29245,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22161,.truncation 4⟩, ⟨26695,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33787,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24495,.truncation 3⟩, ⟨24497,.neighbor⟩, ⟨24498,.truncation 3⟩, ⟨24813,.neighbor⟩, ⟨29245,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage951

namespace Stage952

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22197,.truncation 4⟩, ⟨27361,.truncation 2⟩, ⟨31386,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24809,.truncation 3⟩, ⟨29634,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22185,.truncation 4⟩, ⟨26692,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32186,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24528,.truncation 3⟩, ⟨24809,.neighbor⟩, ⟨29243,.truncation 1⟩, ⟨29634,.neighbor⟩, ⟨29912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22173,.truncation 4⟩, ⟨26692,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32986,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24528,.truncation 3⟩, ⟨24809,.neighbor⟩, ⟨29243,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22161,.truncation 4⟩, ⟨26692,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33786,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24491,.truncation 3⟩, ⟨24492,.neighbor⟩, ⟨24495,.truncation 3⟩, ⟨24497,.neighbor⟩, ⟨24498,.truncation 3⟩, ⟨24809,.neighbor⟩, ⟨29243,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage952

private def plans : List Plan := [⟨Stage951.overrides,Stage951.pieces⟩, ⟨Stage952.overrides,Stage952.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 952 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2551 (ordinaryHeadBands% 2551,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 950 Rebate800OrdinaryScanReads948To950.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 950<headSlot k) (high : headSlot k≤952) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 951 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 952 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 951=2551 by decide +kernel] at lower
  rw [show firstHeadScore 952=2552 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2551≤k := lower.trans starts
  have beforeEnd : k<2560 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 950 952
    Rebate800OrdinaryScanReads948To950.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads950To952

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads952To954

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage953

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22195,.truncation 4⟩, ⟨27359,.truncation 2⟩, ⟨31385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24806,.truncation 3⟩, ⟨29632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22183,.truncation 4⟩, ⟨26689,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24526,.truncation 3⟩, ⟨24527,.neighbor⟩, ⟨24528,.truncation 3⟩, ⟨24806,.neighbor⟩, ⟨29241,.truncation 1⟩, ⟨29632,.neighbor⟩, ⟨29911,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22171,.truncation 4⟩, ⟨26689,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24524,.truncation 3⟩, ⟨24806,.neighbor⟩, ⟨29241,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22159,.truncation 4⟩, ⟨26689,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24488,.truncation 3⟩, ⟨24489,.neighbor⟩, ⟨24491,.truncation 3⟩, ⟨24806,.neighbor⟩, ⟨29241,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage953

namespace Stage954

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22180,.truncation 4⟩, ⟨27356,.truncation 2⟩, ⟨31384,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24803,.truncation 3⟩, ⟨29630,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22166,.truncation 4⟩, ⟨26686,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32184,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24524,.truncation 3⟩, ⟨24803,.neighbor⟩, ⟨29239,.truncation 1⟩, ⟨29630,.neighbor⟩, ⟨29910,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22153,.truncation 4⟩, ⟨26686,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32984,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24520,.truncation 3⟩, ⟨24521,.neighbor⟩, ⟨24524,.truncation 3⟩, ⟨24803,.neighbor⟩, ⟨29239,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22139,.truncation 4⟩, ⟨26686,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33784,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24483,.truncation 3⟩, ⟨24484,.neighbor⟩, ⟨24485,.truncation 3⟩, ⟨24803,.neighbor⟩, ⟨29239,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage954

private def plans : List Plan := [⟨Stage953.overrides,Stage953.pieces⟩, ⟨Stage954.overrides,Stage954.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 954 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2553 (ordinaryHeadBands% 2553,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 952 Rebate800OrdinaryScanReads950To952.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 952<headSlot k) (high : headSlot k≤954) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 953 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 954 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 953=2553 by decide +kernel] at lower
  rw [show firstHeadScore 954=2554 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2553≤k := lower.trans starts
  have beforeEnd : k<2562 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 952 954
    Rebate800OrdinaryScanReads950To952.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads952To954

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads954To956

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage955

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22180,.truncation 4⟩, ⟨27354,.truncation 2⟩, ⟨31383,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24799,.truncation 3⟩, ⟨29628,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22167,.truncation 4⟩, ⟨26683,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32183,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24520,.truncation 3⟩, ⟨24522,.neighbor⟩, ⟨24524,.truncation 3⟩, ⟨24799,.neighbor⟩, ⟨29237,.truncation 1⟩, ⟨29628,.neighbor⟩, ⟨29908,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22154,.truncation 4⟩, ⟨26683,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32983,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24516,.truncation 3⟩, ⟨24518,.neighbor⟩, ⟨24519,.truncation 3⟩, ⟨24799,.neighbor⟩, ⟨29237,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22141,.truncation 4⟩, ⟨26683,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33783,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24483,.truncation 3⟩, ⟨24484,.neighbor⟩, ⟨24485,.truncation 3⟩, ⟨24799,.neighbor⟩, ⟨29237,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage955

namespace Stage956

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22178,.truncation 4⟩, ⟨27352,.truncation 2⟩, ⟨31382,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24796,.truncation 3⟩, ⟨29626,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22166,.truncation 4⟩, ⟨26680,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32182,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24516,.truncation 3⟩, ⟨24796,.neighbor⟩, ⟨29235,.truncation 1⟩, ⟨29626,.neighbor⟩, ⟨29907,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22154,.truncation 4⟩, ⟨26680,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32982,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24515,.truncation 3⟩, ⟨24796,.neighbor⟩, ⟨29235,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22141,.truncation 4⟩, ⟨26680,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33782,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24478,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨24483,.truncation 3⟩, ⟨24796,.neighbor⟩, ⟨29235,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage956

private def plans : List Plan := [⟨Stage955.overrides,Stage955.pieces⟩, ⟨Stage956.overrides,Stage956.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 956 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2555 (ordinaryHeadBands% 2555,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 954 Rebate800OrdinaryScanReads952To954.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 954<headSlot k) (high : headSlot k≤956) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 955 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 956 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 955=2555 by decide +kernel] at lower
  rw [show firstHeadScore 956=2556 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2555≤k := lower.trans starts
  have beforeEnd : k<2564 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 954 956
    Rebate800OrdinaryScanReads952To954.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads954To956

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads956To958

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage957

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22167,.truncation 4⟩, ⟨27349,.truncation 2⟩, ⟨31381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24793,.truncation 3⟩, ⟨29624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22153,.truncation 4⟩, ⟨26677,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24515,.truncation 3⟩, ⟨24793,.neighbor⟩, ⟨29233,.truncation 1⟩, ⟨29624,.neighbor⟩, ⟨29906,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22140,.truncation 4⟩, ⟨26677,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24509,.truncation 3⟩, ⟨24510,.neighbor⟩, ⟨24511,.truncation 3⟩, ⟨24512,.neighbor⟩, ⟨24514,.truncation 3⟩, ⟨24793,.neighbor⟩, ⟨29233,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22126,.truncation 4⟩, ⟨26677,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24472,.truncation 3⟩, ⟨24473,.neighbor⟩, ⟨24475,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨24481,.truncation 3⟩, ⟨24793,.neighbor⟩, ⟨29233,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage957

namespace Stage958

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22164,.truncation 4⟩, ⟨27347,.truncation 2⟩, ⟨31380,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24789,.truncation 3⟩, ⟨29622,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22150,.truncation 4⟩, ⟨26674,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32180,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24509,.truncation 3⟩, ⟨24510,.neighbor⟩, ⟨24511,.truncation 3⟩, ⟨24512,.neighbor⟩, ⟨24514,.truncation 3⟩, ⟨24789,.neighbor⟩, ⟨29231,.truncation 1⟩, ⟨29622,.neighbor⟩, ⟨29904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22137,.truncation 4⟩, ⟨26674,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32980,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24509,.truncation 3⟩, ⟨24512,.neighbor⟩, ⟨24513,.truncation 3⟩, ⟨24789,.neighbor⟩, ⟨29231,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22123,.truncation 4⟩, ⟨26674,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33780,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24469,.truncation 3⟩, ⟨24470,.neighbor⟩, ⟨24472,.truncation 3⟩, ⟨24473,.neighbor⟩, ⟨24474,.truncation 3⟩, ⟨24789,.neighbor⟩, ⟨29231,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage958

private def plans : List Plan := [⟨Stage957.overrides,Stage957.pieces⟩, ⟨Stage958.overrides,Stage958.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 958 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2557 (ordinaryHeadBands% 2557,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 956 Rebate800OrdinaryScanReads954To956.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 956<headSlot k) (high : headSlot k≤958) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 957 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 958 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 957=2557 by decide +kernel] at lower
  rw [show firstHeadScore 958=2558 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2557≤k := lower.trans starts
  have beforeEnd : k<2566 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 956 958
    Rebate800OrdinaryScanReads954To956.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads956To958

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads958To960

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage959

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22159,.truncation 4⟩, ⟨27345,.truncation 2⟩, ⟨31379,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24786,.truncation 3⟩, ⟨29620,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22145,.truncation 4⟩, ⟨26671,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32179,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24509,.truncation 3⟩, ⟨24512,.neighbor⟩, ⟨24513,.truncation 3⟩, ⟨24786,.neighbor⟩, ⟨29229,.truncation 1⟩, ⟨29620,.neighbor⟩, ⟨29903,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22131,.truncation 4⟩, ⟨26671,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32979,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24505,.truncation 3⟩, ⟨24506,.neighbor⟩, ⟨24507,.truncation 3⟩, ⟨24786,.neighbor⟩, ⟨29229,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22117,.truncation 4⟩, ⟨26671,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33779,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24467,.truncation 3⟩, ⟨24468,.neighbor⟩, ⟨24469,.truncation 3⟩, ⟨24470,.neighbor⟩, ⟨24472,.truncation 3⟩, ⟨24786,.neighbor⟩, ⟨29229,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage959

namespace Stage960

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22155,.truncation 4⟩, ⟨27343,.truncation 2⟩, ⟨31378,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24783,.truncation 3⟩, ⟨29618,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22142,.truncation 4⟩, ⟨26668,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32178,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24505,.truncation 3⟩, ⟨24506,.neighbor⟩, ⟨24507,.truncation 3⟩, ⟨24783,.neighbor⟩, ⟨29227,.truncation 1⟩, ⟨29618,.neighbor⟩, ⟨29902,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22128,.truncation 4⟩, ⟨26668,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32978,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24499,.truncation 3⟩, ⟨24500,.neighbor⟩, ⟨24503,.truncation 3⟩, ⟨24783,.neighbor⟩, ⟨29227,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22114,.truncation 4⟩, ⟨26668,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33778,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24464,.truncation 3⟩, ⟨24466,.neighbor⟩, ⟨24467,.truncation 3⟩, ⟨24783,.neighbor⟩, ⟨29227,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage960

private def plans : List Plan := [⟨Stage959.overrides,Stage959.pieces⟩, ⟨Stage960.overrides,Stage960.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 960 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2559 (ordinaryHeadBands% 2559,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 958 Rebate800OrdinaryScanReads956To958.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 958<headSlot k) (high : headSlot k≤960) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 959 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 960 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 959=2559 by decide +kernel] at lower
  rw [show firstHeadScore 960=2560 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2559≤k := lower.trans starts
  have beforeEnd : k<2568 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 958 960
    Rebate800OrdinaryScanReads956To958.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads958To960

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads960To962

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage961

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22147,.truncation 4⟩, ⟨27340,.truncation 2⟩, ⟨31377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24779,.truncation 3⟩, ⟨29616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22133,.truncation 4⟩, ⟨26665,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24499,.truncation 3⟩, ⟨24500,.neighbor⟩, ⟨24503,.truncation 3⟩, ⟨24779,.neighbor⟩, ⟨29225,.truncation 1⟩, ⟨29616,.neighbor⟩, ⟨29901,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22119,.truncation 4⟩, ⟨26665,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24499,.truncation 3⟩, ⟨24500,.neighbor⟩, ⟨24503,.truncation 3⟩, ⟨24779,.neighbor⟩, ⟨29225,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22105,.truncation 4⟩, ⟨26665,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24460,.truncation 3⟩, ⟨24461,.neighbor⟩, ⟨24463,.truncation 3⟩, ⟨24779,.neighbor⟩, ⟨29225,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage961

namespace Stage962

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22146,.truncation 4⟩, ⟨27338,.truncation 2⟩, ⟨31376,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24776,.truncation 3⟩, ⟨29614,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22132,.truncation 4⟩, ⟨26662,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32176,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24499,.truncation 3⟩, ⟨24500,.neighbor⟩, ⟨24502,.truncation 3⟩, ⟨24776,.neighbor⟩, ⟨29223,.truncation 1⟩, ⟨29614,.neighbor⟩, ⟨29899,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22118,.truncation 4⟩, ⟨26662,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32976,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24495,.truncation 3⟩, ⟨24496,.neighbor⟩, ⟨24499,.truncation 3⟩, ⟨24776,.neighbor⟩, ⟨29223,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22104,.truncation 4⟩, ⟨26662,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33776,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24460,.truncation 3⟩, ⟨24461,.neighbor⟩, ⟨24463,.truncation 3⟩, ⟨24776,.neighbor⟩, ⟨29223,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage962

private def plans : List Plan := [⟨Stage961.overrides,Stage961.pieces⟩, ⟨Stage962.overrides,Stage962.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 962 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2561 (ordinaryHeadBands% 2561,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 960 Rebate800OrdinaryScanReads958To960.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 960<headSlot k) (high : headSlot k≤962) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 961 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 962 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 961=2561 by decide +kernel] at lower
  rw [show firstHeadScore 962=2562 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2561≤k := lower.trans starts
  have beforeEnd : k<2570 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 960 962
    Rebate800OrdinaryScanReads958To960.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads960To962

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads962To964

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage963

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22139,.truncation 4⟩, ⟨27336,.truncation 2⟩, ⟨31375,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24773,.truncation 3⟩, ⟨29612,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22125,.truncation 4⟩, ⟨26659,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32175,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24495,.truncation 3⟩, ⟨24496,.neighbor⟩, ⟨24499,.truncation 3⟩, ⟨24773,.neighbor⟩, ⟨29222,.truncation 1⟩, ⟨29612,.neighbor⟩, ⟨29898,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22110,.truncation 4⟩, ⟨26659,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32975,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24495,.truncation 3⟩, ⟨24497,.neighbor⟩, ⟨24498,.truncation 3⟩, ⟨24773,.neighbor⟩, ⟨29222,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22096,.truncation 4⟩, ⟨26659,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33775,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24455,.truncation 3⟩, ⟨24457,.neighbor⟩, ⟨24459,.truncation 3⟩, ⟨24773,.neighbor⟩, ⟨29222,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage963

namespace Stage964

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22144,.truncation 4⟩, ⟨27334,.truncation 2⟩, ⟨31374,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24770,.truncation 3⟩, ⟨29610,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22131,.truncation 4⟩, ⟨26657,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32174,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24495,.truncation 3⟩, ⟨24497,.neighbor⟩, ⟨24498,.truncation 3⟩, ⟨24770,.neighbor⟩, ⟨29219,.truncation 1⟩, ⟨29610,.neighbor⟩, ⟨29897,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22119,.truncation 4⟩, ⟨26657,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32974,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24491,.truncation 3⟩, ⟨24492,.neighbor⟩, ⟨24494,.truncation 3⟩, ⟨24497,.neighbor⟩, ⟨24498,.truncation 3⟩, ⟨24770,.neighbor⟩, ⟨29219,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22106,.truncation 4⟩, ⟨26657,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33774,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24449,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24455,.truncation 3⟩, ⟨24457,.neighbor⟩, ⟨24458,.truncation 3⟩, ⟨24770,.neighbor⟩, ⟨29219,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage964

private def plans : List Plan := [⟨Stage963.overrides,Stage963.pieces⟩, ⟨Stage964.overrides,Stage964.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 964 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2563 (ordinaryHeadBands% 2563,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 962 Rebate800OrdinaryScanReads960To962.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 962<headSlot k) (high : headSlot k≤964) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 963 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 964 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 963=2563 by decide +kernel] at lower
  rw [show firstHeadScore 964=2564 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2563≤k := lower.trans starts
  have beforeEnd : k<2572 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 962 964
    Rebate800OrdinaryScanReads960To962.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads962To964

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads964To966

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage965

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22133,.truncation 4⟩, ⟨27331,.truncation 2⟩, ⟨31373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24766,.truncation 3⟩, ⟨29608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22120,.truncation 4⟩, ⟨26654,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24491,.truncation 3⟩, ⟨24492,.neighbor⟩, ⟨24494,.truncation 3⟩, ⟨24497,.neighbor⟩, ⟨24498,.truncation 3⟩, ⟨24766,.neighbor⟩, ⟨29218,.truncation 1⟩, ⟨29608,.neighbor⟩, ⟨29896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22106,.truncation 4⟩, ⟨26654,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24488,.truncation 3⟩, ⟨24489,.neighbor⟩, ⟨24491,.truncation 3⟩, ⟨24766,.neighbor⟩, ⟨29218,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22093,.truncation 4⟩, ⟨26654,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24448,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24454,.truncation 3⟩, ⟨24766,.neighbor⟩, ⟨29218,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage965

namespace Stage966

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22133,.truncation 4⟩, ⟨27329,.truncation 2⟩, ⟨31372,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24763,.truncation 3⟩, ⟨29606,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22120,.truncation 4⟩, ⟨26651,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32172,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24487,.truncation 3⟩, ⟨24763,.neighbor⟩, ⟨29216,.truncation 1⟩, ⟨29606,.neighbor⟩, ⟨29894,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22107,.truncation 4⟩, ⟨26651,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32972,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24483,.truncation 3⟩, ⟨24484,.neighbor⟩, ⟨24485,.truncation 3⟩, ⟨24763,.neighbor⟩, ⟨29216,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22094,.truncation 4⟩, ⟨26651,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33772,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24447,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24453,.truncation 3⟩, ⟨24763,.neighbor⟩, ⟨29216,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage966

private def plans : List Plan := [⟨Stage965.overrides,Stage965.pieces⟩, ⟨Stage966.overrides,Stage966.pieces⟩]

def packed := Rebate800OrdinaryBoundary966.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2565 (ordinaryHeadBands% 2565,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 964 Rebate800OrdinaryScanReads962To964.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 964<headSlot k) (high : headSlot k≤966) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 965 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 966 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 965=2565 by decide +kernel] at lower
  rw [show firstHeadScore 966=2566 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2565≤k := lower.trans starts
  have beforeEnd : k<2574 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 964 966
    Rebate800OrdinaryScanReads962To964.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads964To966

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch934To966

theorem certified : Rebate800StageReads.CertifiedBlock 25000 934 966 Rebate800OrdinaryBoundary934.packed Rebate800OrdinaryBoundary966.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads934To936.block).append Rebate800OrdinaryScanReads936To938.block).append Rebate800OrdinaryScanReads938To940.block).append Rebate800OrdinaryScanReads940To942.block).append Rebate800OrdinaryScanReads942To944.block).append Rebate800OrdinaryScanReads944To946.block).append Rebate800OrdinaryScanReads946To948.block).append Rebate800OrdinaryScanReads948To950.block).append Rebate800OrdinaryScanReads950To952.block).append Rebate800OrdinaryScanReads952To954.block).append Rebate800OrdinaryScanReads954To956.block).append Rebate800OrdinaryScanReads956To958.block).append Rebate800OrdinaryScanReads958To960.block).append Rebate800OrdinaryScanReads960To962.block).append Rebate800OrdinaryScanReads962To964.block).append Rebate800OrdinaryScanReads964To966.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch934To966
