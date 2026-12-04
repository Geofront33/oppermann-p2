import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStage2
import OppermannP2.HalfTerminalQuadraticRebate800BufferedReads

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2To6

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage3

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26283,.truncation 4⟩, ⟨29491,.truncation 2⟩, ⟨29492,.quadratic (2438887252747701)⟩, ⟨32335,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27889,.truncation 3⟩, ⟨31094,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26283,.truncation 4⟩, ⟨29490,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33135,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27887,.truncation 3⟩, ⟨27889,.neighbor⟩, ⟨31091,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26283,.truncation 4⟩, ⟨29490,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33935,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27887,.truncation 3⟩, ⟨27889,.neighbor⟩, ⟨31091,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26282,.truncation 4⟩, ⟨29490,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27887,.truncation 3⟩, ⟨27889,.neighbor⟩, ⟨31091,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage3

namespace Stage4

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864749944109), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778856245991), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29490,.truncation 2⟩, ⟨32334,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨30840,.truncation 2⟩, ⟨31093,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29487,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33134,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨30840,.truncation 2⟩, ⟨31090,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29487,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33934,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨30840,.truncation 2⟩, ⟨31090,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29487,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨30840,.truncation 2⟩, ⟨31090,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage4

namespace Stage5

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29233,.truncation 3⟩, ⟨29488,.truncation 2⟩, ⟨32333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27883,.truncation 3⟩, ⟨31092,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29233,.truncation 3⟩, ⟨29484,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27880,.truncation 3⟩, ⟨27883,.neighbor⟩, ⟨31088,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29233,.truncation 3⟩, ⟨29484,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27880,.truncation 3⟩, ⟨27883,.neighbor⟩, ⟨31088,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29233,.truncation 3⟩, ⟨29484,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27880,.truncation 3⟩, ⟨27883,.neighbor⟩, ⟨31088,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage5

namespace Stage6

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29486,.truncation 2⟩, ⟨32332,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨30836,.truncation 2⟩, ⟨31092,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29482,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33132,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨30836,.truncation 2⟩, ⟨31087,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29482,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33932,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨30836,.truncation 2⟩, ⟨31087,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29482,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨30836,.truncation 2⟩, ⟨31087,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage6

private def plans : List Plan := [⟨Stage3.overrides,Stage3.pieces⟩, ⟨Stage4.overrides,Stage4.pieces⟩, ⟨Stage5.overrides,Stage5.pieces⟩, ⟨Stage6.overrides,Stage6.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 6 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

def reads : ℕ → PackedState → Bool := (fun stage words =>
  let k := 1600+stage
  let readsRow (i : Fin 544) :=
    decide (rawOffer words.read (feeAddress (Rebate800Budget.rowLo i) k 0)
      (Rebate800Budget.rowHi i-Rebate800Budget.rowLo i) ≤
        (Rebate800Budget.trimAt i*(Rebate800FeeData.fees i k+25000):ℕ))
  readsRow 0 && readsRow 543)

theorem checked : scanReads reads 2 Rebate800OrdinaryStage2.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 6 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryStage2.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 2<k) (last : k≤6) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryStage2.state large fits band scope side)).2 k first last

#print axioms checked_reads

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2To6
