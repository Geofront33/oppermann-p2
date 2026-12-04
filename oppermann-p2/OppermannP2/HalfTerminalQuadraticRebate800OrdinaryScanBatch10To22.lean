import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanReads6To10
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads10To14

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage11

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26232,.truncation 4⟩, ⟨29475,.truncation 2⟩, ⟨32327,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27864,.truncation 3⟩, ⟨31086,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26231,.truncation 4⟩, ⟨29467,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33127,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27857,.truncation 3⟩, ⟨27864,.neighbor⟩, ⟨31077,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26230,.truncation 4⟩, ⟨29467,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33927,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27857,.truncation 3⟩, ⟨27864,.neighbor⟩, ⟨31077,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26230,.truncation 4⟩, ⟨29467,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27857,.truncation 3⟩, ⟨27864,.neighbor⟩, ⟨31077,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage11

namespace Stage12

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29212,.truncation 3⟩, ⟨29473,.truncation 2⟩, ⟨32326,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27861,.truncation 3⟩, ⟨31085,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29212,.truncation 3⟩, ⟨29465,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33126,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27857,.truncation 3⟩, ⟨27861,.neighbor⟩, ⟨31075,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29212,.truncation 3⟩, ⟨29465,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33926,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27857,.truncation 3⟩, ⟨27861,.neighbor⟩, ⟨31075,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29212,.truncation 3⟩, ⟨29465,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27857,.truncation 3⟩, ⟨27861,.neighbor⟩, ⟨31075,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage12

namespace Stage13

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26223,.truncation 4⟩, ⟨29471,.truncation 2⟩, ⟨32325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27858,.truncation 3⟩, ⟨31083,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26221,.truncation 4⟩, ⟨29462,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27849,.truncation 3⟩, ⟨27858,.neighbor⟩, ⟨31073,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26221,.truncation 4⟩, ⟨29462,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27849,.truncation 3⟩, ⟨27858,.neighbor⟩, ⟨31073,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26220,.truncation 4⟩, ⟨29462,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27849,.truncation 3⟩, ⟨27858,.neighbor⟩, ⟨31073,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage13

namespace Stage14

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26218,.truncation 4⟩, ⟨29469,.truncation 2⟩, ⟨32324,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27855,.truncation 3⟩, ⟨31082,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26217,.truncation 4⟩, ⟨29459,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33124,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27845,.truncation 3⟩, ⟨27855,.neighbor⟩, ⟨31071,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26216,.truncation 4⟩, ⟨29459,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33924,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27845,.truncation 3⟩, ⟨27855,.neighbor⟩, ⟨31071,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26215,.truncation 4⟩, ⟨29459,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27845,.truncation 3⟩, ⟨27855,.neighbor⟩, ⟨31071,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage14

private def plans : List Plan := [⟨Stage11.overrides,Stage11.pieces⟩, ⟨Stage12.overrides,Stage12.pieces⟩, ⟨Stage13.overrides,Stage13.pieces⟩, ⟨Stage14.overrides,Stage14.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 14 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1611 (ordinaryHeadBands% 1611,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 10 Rebate800OrdinaryScanReads6To10.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 14 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads6To10.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 10<k) (last : k≤14) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads6To10.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 10<headSlot k) (high : headSlot k≤14) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 11 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 14 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 11=1611 by decide +kernel] at lower
  rw [show firstHeadScore 14=1614 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1611≤k := lower.trans starts
  have beforeEnd : k<1622 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 11 15 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads6To10.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads10To14

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads14To18

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage15

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26224,.truncation 4⟩, ⟨29466,.truncation 2⟩, ⟨32323,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27852,.truncation 3⟩, ⟨31081,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26223,.truncation 4⟩, ⟨29455,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33123,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27841,.truncation 3⟩, ⟨27852,.neighbor⟩, ⟨31069,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26222,.truncation 4⟩, ⟨29455,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33923,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27841,.truncation 3⟩, ⟨27852,.neighbor⟩, ⟨31069,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26222,.truncation 4⟩, ⟨29455,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27841,.truncation 3⟩, ⟨27852,.neighbor⟩, ⟨31069,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage15

namespace Stage16

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26207,.truncation 4⟩, ⟨29464,.truncation 2⟩, ⟨32322,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27848,.truncation 3⟩, ⟨31079,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26206,.truncation 4⟩, ⟨29452,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33122,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27837,.truncation 3⟩, ⟨27848,.neighbor⟩, ⟨31067,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26205,.truncation 4⟩, ⟨29452,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33922,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27837,.truncation 3⟩, ⟨27848,.neighbor⟩, ⟨31067,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26204,.truncation 4⟩, ⟨29452,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27837,.truncation 3⟩, ⟨27848,.neighbor⟩, ⟨31067,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage16

namespace Stage17

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26214,.truncation 4⟩, ⟨29461,.truncation 2⟩, ⟨29462,.quadratic (2443692081930009)⟩, ⟨32321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27845,.truncation 3⟩, ⟨31078,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26213,.truncation 4⟩, ⟨29449,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27832,.truncation 3⟩, ⟨27845,.neighbor⟩, ⟨31064,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26212,.truncation 4⟩, ⟨29449,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27832,.truncation 3⟩, ⟨27845,.neighbor⟩, ⟨31064,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26211,.truncation 4⟩, ⟨29449,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27832,.truncation 3⟩, ⟨27845,.neighbor⟩, ⟨31064,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage17

namespace Stage18

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26215,.truncation 4⟩, ⟨29458,.truncation 2⟩, ⟨29459,.quadratic (2444169094296029)⟩, ⟨32320,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27841,.truncation 3⟩, ⟨31076,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26214,.truncation 4⟩, ⟨29445,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33120,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27828,.truncation 3⟩, ⟨27841,.neighbor⟩, ⟨31061,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26212,.truncation 4⟩, ⟨29445,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33920,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27828,.truncation 3⟩, ⟨27841,.neighbor⟩, ⟨31061,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26210,.truncation 4⟩, ⟨29445,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27828,.truncation 3⟩, ⟨27841,.neighbor⟩, ⟨31061,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage18

private def plans : List Plan := [⟨Stage15.overrides,Stage15.pieces⟩, ⟨Stage16.overrides,Stage16.pieces⟩, ⟨Stage17.overrides,Stage17.pieces⟩, ⟨Stage18.overrides,Stage18.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 18 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1615 (ordinaryHeadBands% 1615,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 14 Rebate800OrdinaryScanReads10To14.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 18 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads10To14.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 14<k) (last : k≤18) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads10To14.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 14<headSlot k) (high : headSlot k≤18) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 15 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 18 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 15=1615 by decide +kernel] at lower
  rw [show firstHeadScore 18=1618 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1615≤k := lower.trans starts
  have beforeEnd : k<1626 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 15 19 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads10To14.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads14To18

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads18To22

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage19

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29457,.truncation 2⟩, ⟨32319,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨30810,.truncation 2⟩, ⟨31075,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29442,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33119,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨30810,.truncation 2⟩, ⟨31060,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29442,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33919,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨30810,.truncation 2⟩, ⟨31060,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29442,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨30810,.truncation 2⟩, ⟨31060,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage19

namespace Stage20

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26187,.truncation 4⟩, ⟨29455,.truncation 2⟩, ⟨32318,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27835,.truncation 3⟩, ⟨31074,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26185,.truncation 4⟩, ⟨29439,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33118,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27820,.truncation 3⟩, ⟨27835,.neighbor⟩, ⟨31058,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26184,.truncation 4⟩, ⟨29439,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33918,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27820,.truncation 3⟩, ⟨27835,.neighbor⟩, ⟨31058,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26183,.truncation 4⟩, ⟨29439,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27820,.truncation 3⟩, ⟨27835,.neighbor⟩, ⟨31058,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage20

namespace Stage21

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29185,.truncation 3⟩, ⟨29453,.truncation 2⟩, ⟨32317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27832,.truncation 3⟩, ⟨31073,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29185,.truncation 3⟩, ⟨29437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27820,.truncation 3⟩, ⟨27832,.neighbor⟩, ⟨31057,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29185,.truncation 3⟩, ⟨29437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27820,.truncation 3⟩, ⟨27832,.neighbor⟩, ⟨31057,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29185,.truncation 3⟩, ⟨29437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27820,.truncation 3⟩, ⟨27832,.neighbor⟩, ⟨31057,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage21

namespace Stage22

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29451,.truncation 2⟩, ⟨32316,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨30804,.truncation 2⟩, ⟨31073,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29434,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33116,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨30804,.truncation 2⟩, ⟨31056,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29434,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33916,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨30804,.truncation 2⟩, ⟨31056,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29434,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨30804,.truncation 2⟩, ⟨31056,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage22

private def plans : List Plan := [⟨Stage19.overrides,Stage19.pieces⟩, ⟨Stage20.overrides,Stage20.pieces⟩, ⟨Stage21.overrides,Stage21.pieces⟩, ⟨Stage22.overrides,Stage22.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 22 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1619 (ordinaryHeadBands% 1619,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 18 Rebate800OrdinaryScanReads14To18.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 22 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads14To18.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 18<k) (last : k≤22) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads14To18.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 18<headSlot k) (high : headSlot k≤22) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 19 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 22 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 19=1619 by decide +kernel] at lower
  rw [show firstHeadScore 22=1622 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1619≤k := lower.trans starts
  have beforeEnd : k<1630 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 19 23 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads14To18.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads18To22

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch10To22

noncomputable def packed := Rebate800OrdinaryScanReads18To22.packed

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 22 packed.read :=
  Rebate800OrdinaryScanReads18To22.state large fits band scope side

theorem covered : Rebate800StageReads.CoveredStages 25000 11 23 := ((Rebate800OrdinaryScanReads10To14.covered).append Rebate800OrdinaryScanReads14To18.covered).append Rebate800OrdinaryScanReads18To22.covered

#print axioms covered

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch10To22
