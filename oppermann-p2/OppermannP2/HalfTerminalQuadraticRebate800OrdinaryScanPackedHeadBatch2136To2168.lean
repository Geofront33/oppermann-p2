import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2136
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticRebate800StateReceipt
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.HalfTerminalQuadraticRebate800PackedHead
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2168

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2136To2138

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2137

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15735,.truncation 2⟩, ⟨16551,.fallback⟩, ⟨27337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9934,.truncation 3⟩, ⟨21536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14557,.truncation 2⟩, ⟨15735,.neighbor⟩, ⟨16535,.truncation 2⟩, ⟨16551,.fallback⟩, ⟨28137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21150,.truncation 1⟩, ⟨21536,.neighbor⟩, ⟨22336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21150,.truncation 1⟩, ⟨22336,.neighbor⟩, ⟨23136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15735,16551)]
  | 1, true => [(16535,16551)]
  | _, _ => []

end Stage2137

namespace Stage2138

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15711,.truncation 2⟩, ⟨16527,.fallback⟩, ⟨27329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9902,.truncation 3⟩, ⟨21520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14533,.truncation 2⟩, ⟨15711,.neighbor⟩, ⟨16511,.truncation 2⟩, ⟨16527,.fallback⟩, ⟨28129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21134,.truncation 1⟩, ⟨21520,.neighbor⟩, ⟨22320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21134,.truncation 1⟩, ⟨22320,.neighbor⟩, ⟨23120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15711,16527)]
  | 1, true => [(16511,16527)]
  | _, _ => []

end Stage2138

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2137.overrides,Stage2137.pieces⟩,Stage2137.quadraticRuns⟩,Stage2137.fullRuns⟩, ⟨⟨⟨Stage2138.overrides,Stage2138.pieces⟩,Stage2138.quadraticRuns⟩,Stage2138.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2138 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6601 (ordinaryHeadBands% 6601,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2137 => ordinaryPackedHeadCaps% 6601,8
  | 2138 => ordinaryPackedHeadCaps% 6609,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2136 Rebate800OrdinaryBoundary2136.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2136<headSlot k) (high : headSlot k≤2138) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2137 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2138 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2137=6601 by decide +kernel] at lower
  rw [show firstHeadScore 2138=6609 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6601≤k := lower.trans starts
  have beforeEnd : k<6617 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2136<slot) (high : slot≤2138) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2136 2138
    Rebate800OrdinaryBoundary2136.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2136To2138

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2138To2140

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2139

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15687,.truncation 2⟩, ⟨16503,.fallback⟩, ⟨27321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9870,.truncation 3⟩, ⟨21504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14509,.truncation 2⟩, ⟨15687,.neighbor⟩, ⟨16487,.truncation 2⟩, ⟨16503,.fallback⟩, ⟨28121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21118,.truncation 1⟩, ⟨21504,.neighbor⟩, ⟨22304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21118,.truncation 1⟩, ⟨22304,.neighbor⟩, ⟨23104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15687,16503)]
  | 1, true => [(16487,16503)]
  | _, _ => []

end Stage2139

namespace Stage2140

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15663,.truncation 2⟩, ⟨16479,.fallback⟩, ⟨27313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9838,.truncation 3⟩, ⟨21488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14485,.truncation 2⟩, ⟨15663,.neighbor⟩, ⟨16463,.truncation 2⟩, ⟨16479,.fallback⟩, ⟨28113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21102,.truncation 1⟩, ⟨21488,.neighbor⟩, ⟨22288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21102,.truncation 1⟩, ⟨22288,.neighbor⟩, ⟨23088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15663,16479)]
  | 1, true => [(16463,16479)]
  | _, _ => []

end Stage2140

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2139.overrides,Stage2139.pieces⟩,Stage2139.quadraticRuns⟩,Stage2139.fullRuns⟩, ⟨⟨⟨Stage2140.overrides,Stage2140.pieces⟩,Stage2140.quadraticRuns⟩,Stage2140.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2140 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6617 (ordinaryHeadBands% 6617,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2139 => ordinaryPackedHeadCaps% 6617,8
  | 2140 => ordinaryPackedHeadCaps% 6625,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2138 Rebate800OrdinaryScanPackedHeadReads2136To2138.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2138<headSlot k) (high : headSlot k≤2140) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2139 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2140 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2139=6617 by decide +kernel] at lower
  rw [show firstHeadScore 2140=6625 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6617≤k := lower.trans starts
  have beforeEnd : k<6633 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2138<slot) (high : slot≤2140) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2138 2140
    Rebate800OrdinaryScanPackedHeadReads2136To2138.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2138To2140

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2140To2142

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2141

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15639,.truncation 2⟩, ⟨16455,.fallback⟩, ⟨27305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9806,.truncation 3⟩, ⟨21472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14461,.truncation 2⟩, ⟨15639,.neighbor⟩, ⟨16439,.truncation 2⟩, ⟨16455,.fallback⟩, ⟨28105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21086,.truncation 1⟩, ⟨21472,.neighbor⟩, ⟨22272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21086,.truncation 1⟩, ⟨22272,.neighbor⟩, ⟨23072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15639,16455)]
  | 1, true => [(16439,16455)]
  | _, _ => []

end Stage2141

namespace Stage2142

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15615,.truncation 2⟩, ⟨16431,.fallback⟩, ⟨27297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9774,.truncation 3⟩, ⟨21456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14437,.truncation 2⟩, ⟨15615,.neighbor⟩, ⟨16415,.truncation 2⟩, ⟨16431,.fallback⟩, ⟨28097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21070,.truncation 1⟩, ⟨21456,.neighbor⟩, ⟨22256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21070,.truncation 1⟩, ⟨22256,.neighbor⟩, ⟨23056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15615,16431)]
  | 1, true => [(16415,16431)]
  | _, _ => []

end Stage2142

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2141.overrides,Stage2141.pieces⟩,Stage2141.quadraticRuns⟩,Stage2141.fullRuns⟩, ⟨⟨⟨Stage2142.overrides,Stage2142.pieces⟩,Stage2142.quadraticRuns⟩,Stage2142.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2142 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6633 (ordinaryHeadBands% 6633,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2141 => ordinaryPackedHeadCaps% 6633,8
  | 2142 => ordinaryPackedHeadCaps% 6641,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2140 Rebate800OrdinaryScanPackedHeadReads2138To2140.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2140<headSlot k) (high : headSlot k≤2142) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2141 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2142 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2141=6633 by decide +kernel] at lower
  rw [show firstHeadScore 2142=6641 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6633≤k := lower.trans starts
  have beforeEnd : k<6649 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2140<slot) (high : slot≤2142) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2140 2142
    Rebate800OrdinaryScanPackedHeadReads2138To2140.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2140To2142

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2142To2144

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2143

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15591,.truncation 2⟩, ⟨16407,.fallback⟩, ⟨27289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9742,.truncation 3⟩, ⟨21440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14413,.truncation 2⟩, ⟨15591,.neighbor⟩, ⟨16391,.truncation 2⟩, ⟨16407,.fallback⟩, ⟨28089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21054,.truncation 1⟩, ⟨21440,.neighbor⟩, ⟨22240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21054,.truncation 1⟩, ⟨22240,.neighbor⟩, ⟨23040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15591,16407)]
  | 1, true => [(16391,16407)]
  | _, _ => []

end Stage2143

namespace Stage2144

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15567,.truncation 2⟩, ⟨16383,.fallback⟩, ⟨27281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9710,.truncation 3⟩, ⟨21424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14389,.truncation 2⟩, ⟨15567,.neighbor⟩, ⟨16367,.truncation 2⟩, ⟨16383,.fallback⟩, ⟨28081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21038,.truncation 1⟩, ⟨21424,.neighbor⟩, ⟨22224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21038,.truncation 1⟩, ⟨22224,.neighbor⟩, ⟨23024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15567,16383)]
  | 1, true => [(16367,16383)]
  | _, _ => []

end Stage2144

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2143.overrides,Stage2143.pieces⟩,Stage2143.quadraticRuns⟩,Stage2143.fullRuns⟩, ⟨⟨⟨Stage2144.overrides,Stage2144.pieces⟩,Stage2144.quadraticRuns⟩,Stage2144.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2144 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6649 (ordinaryHeadBands% 6649,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2143 => ordinaryPackedHeadCaps% 6649,8
  | 2144 => ordinaryPackedHeadCaps% 6657,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2142 Rebate800OrdinaryScanPackedHeadReads2140To2142.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2142<headSlot k) (high : headSlot k≤2144) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2143 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2144 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2143=6649 by decide +kernel] at lower
  rw [show firstHeadScore 2144=6657 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6649≤k := lower.trans starts
  have beforeEnd : k<6665 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2142<slot) (high : slot≤2144) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2142 2144
    Rebate800OrdinaryScanPackedHeadReads2140To2142.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2142To2144

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2144To2146

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2145

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15543,.truncation 2⟩, ⟨16359,.fallback⟩, ⟨27273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9678,.truncation 3⟩, ⟨21408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14365,.truncation 2⟩, ⟨15543,.neighbor⟩, ⟨16343,.truncation 2⟩, ⟨16359,.fallback⟩, ⟨28073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21022,.truncation 1⟩, ⟨21408,.neighbor⟩, ⟨22208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21022,.truncation 1⟩, ⟨22208,.neighbor⟩, ⟨23008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15543,16359)]
  | 1, true => [(16343,16359)]
  | _, _ => []

end Stage2145

namespace Stage2146

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15519,.truncation 2⟩, ⟨16335,.fallback⟩, ⟨27265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9646,.truncation 3⟩, ⟨21392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14341,.truncation 2⟩, ⟨15519,.neighbor⟩, ⟨16319,.truncation 2⟩, ⟨16335,.fallback⟩, ⟨28065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21006,.truncation 1⟩, ⟨21392,.neighbor⟩, ⟨22192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21006,.truncation 1⟩, ⟨22192,.neighbor⟩, ⟨22992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15519,16335)]
  | 1, true => [(16319,16335)]
  | _, _ => []

end Stage2146

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2145.overrides,Stage2145.pieces⟩,Stage2145.quadraticRuns⟩,Stage2145.fullRuns⟩, ⟨⟨⟨Stage2146.overrides,Stage2146.pieces⟩,Stage2146.quadraticRuns⟩,Stage2146.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2146 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6665 (ordinaryHeadBands% 6665,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2145 => ordinaryPackedHeadCaps% 6665,8
  | 2146 => ordinaryPackedHeadCaps% 6673,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2144 Rebate800OrdinaryScanPackedHeadReads2142To2144.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2144<headSlot k) (high : headSlot k≤2146) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2145 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2146 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2145=6665 by decide +kernel] at lower
  rw [show firstHeadScore 2146=6673 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6665≤k := lower.trans starts
  have beforeEnd : k<6681 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2144<slot) (high : slot≤2146) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2144 2146
    Rebate800OrdinaryScanPackedHeadReads2142To2144.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2144To2146

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2146To2148

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2147

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15495,.truncation 2⟩, ⟨16311,.fallback⟩, ⟨27257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9614,.truncation 3⟩, ⟨21376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14317,.truncation 2⟩, ⟨15495,.neighbor⟩, ⟨16295,.truncation 2⟩, ⟨16311,.fallback⟩, ⟨28057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20990,.truncation 1⟩, ⟨21376,.neighbor⟩, ⟨22176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20990,.truncation 1⟩, ⟨22176,.neighbor⟩, ⟨22976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15495,16311)]
  | 1, true => [(16295,16311)]
  | _, _ => []

end Stage2147

namespace Stage2148

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15471,.truncation 2⟩, ⟨16287,.fallback⟩, ⟨27249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9582,.truncation 3⟩, ⟨21360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14293,.truncation 2⟩, ⟨15471,.neighbor⟩, ⟨16271,.truncation 2⟩, ⟨16287,.fallback⟩, ⟨28049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20974,.truncation 1⟩, ⟨21360,.neighbor⟩, ⟨22160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20974,.truncation 1⟩, ⟨22160,.neighbor⟩, ⟨22960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15471,16287)]
  | 1, true => [(16271,16287)]
  | _, _ => []

end Stage2148

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2147.overrides,Stage2147.pieces⟩,Stage2147.quadraticRuns⟩,Stage2147.fullRuns⟩, ⟨⟨⟨Stage2148.overrides,Stage2148.pieces⟩,Stage2148.quadraticRuns⟩,Stage2148.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2148 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6681 (ordinaryHeadBands% 6681,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2147 => ordinaryPackedHeadCaps% 6681,8
  | 2148 => ordinaryPackedHeadCaps% 6689,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2146 Rebate800OrdinaryScanPackedHeadReads2144To2146.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2146<headSlot k) (high : headSlot k≤2148) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2147 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2148 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2147=6681 by decide +kernel] at lower
  rw [show firstHeadScore 2148=6689 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6681≤k := lower.trans starts
  have beforeEnd : k<6697 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2146<slot) (high : slot≤2148) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2146 2148
    Rebate800OrdinaryScanPackedHeadReads2144To2146.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2146To2148

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2148To2150

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2149

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15447,.truncation 2⟩, ⟨16263,.fallback⟩, ⟨27241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9550,.truncation 3⟩, ⟨21344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14269,.truncation 2⟩, ⟨15447,.neighbor⟩, ⟨16247,.truncation 2⟩, ⟨16263,.fallback⟩, ⟨28041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20958,.truncation 1⟩, ⟨21344,.neighbor⟩, ⟨22144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20958,.truncation 1⟩, ⟨22144,.neighbor⟩, ⟨22944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15447,16263)]
  | 1, true => [(16247,16263)]
  | _, _ => []

end Stage2149

namespace Stage2150

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15423,.truncation 2⟩, ⟨16239,.fallback⟩, ⟨27233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9518,.truncation 3⟩, ⟨21328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14245,.truncation 2⟩, ⟨15423,.neighbor⟩, ⟨16223,.truncation 2⟩, ⟨16239,.fallback⟩, ⟨28033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20942,.truncation 1⟩, ⟨21328,.neighbor⟩, ⟨22128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20942,.truncation 1⟩, ⟨22128,.neighbor⟩, ⟨22928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15423,16239)]
  | 1, true => [(16223,16239)]
  | _, _ => []

end Stage2150

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2149.overrides,Stage2149.pieces⟩,Stage2149.quadraticRuns⟩,Stage2149.fullRuns⟩, ⟨⟨⟨Stage2150.overrides,Stage2150.pieces⟩,Stage2150.quadraticRuns⟩,Stage2150.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2150 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6697 (ordinaryHeadBands% 6697,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2149 => ordinaryPackedHeadCaps% 6697,8
  | 2150 => ordinaryPackedHeadCaps% 6705,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2148 Rebate800OrdinaryScanPackedHeadReads2146To2148.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2148<headSlot k) (high : headSlot k≤2150) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2149 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2150 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2149=6697 by decide +kernel] at lower
  rw [show firstHeadScore 2150=6705 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6697≤k := lower.trans starts
  have beforeEnd : k<6713 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2148<slot) (high : slot≤2150) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2148 2150
    Rebate800OrdinaryScanPackedHeadReads2146To2148.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2148To2150

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2150To2152

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2151

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15399,.truncation 2⟩, ⟨16215,.fallback⟩, ⟨27225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9486,.truncation 3⟩, ⟨21312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14221,.truncation 2⟩, ⟨15399,.neighbor⟩, ⟨16199,.truncation 2⟩, ⟨16215,.fallback⟩, ⟨28025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20926,.truncation 1⟩, ⟨21312,.neighbor⟩, ⟨22112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20926,.truncation 1⟩, ⟨22112,.neighbor⟩, ⟨22912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15399,16215)]
  | 1, true => [(16199,16215)]
  | _, _ => []

end Stage2151

namespace Stage2152

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15375,.truncation 2⟩, ⟨16191,.fallback⟩, ⟨27217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9454,.truncation 3⟩, ⟨21296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14197,.truncation 2⟩, ⟨15375,.neighbor⟩, ⟨16175,.truncation 2⟩, ⟨16191,.fallback⟩, ⟨28017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20910,.truncation 1⟩, ⟨21296,.neighbor⟩, ⟨22096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20910,.truncation 1⟩, ⟨22096,.neighbor⟩, ⟨22896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15375,16191)]
  | 1, true => [(16175,16191)]
  | _, _ => []

end Stage2152

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2151.overrides,Stage2151.pieces⟩,Stage2151.quadraticRuns⟩,Stage2151.fullRuns⟩, ⟨⟨⟨Stage2152.overrides,Stage2152.pieces⟩,Stage2152.quadraticRuns⟩,Stage2152.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2152 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6713 (ordinaryHeadBands% 6713,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2151 => ordinaryPackedHeadCaps% 6713,8
  | 2152 => ordinaryPackedHeadCaps% 6721,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2150 Rebate800OrdinaryScanPackedHeadReads2148To2150.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2150<headSlot k) (high : headSlot k≤2152) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2151 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2152 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2151=6713 by decide +kernel] at lower
  rw [show firstHeadScore 2152=6721 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6713≤k := lower.trans starts
  have beforeEnd : k<6729 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2150<slot) (high : slot≤2152) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2150 2152
    Rebate800OrdinaryScanPackedHeadReads2148To2150.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2150To2152

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2152To2154

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2153

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15351,.truncation 2⟩, ⟨16167,.fallback⟩, ⟨27209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9422,.truncation 3⟩, ⟨21280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14173,.truncation 2⟩, ⟨15351,.neighbor⟩, ⟨16151,.truncation 2⟩, ⟨16167,.fallback⟩, ⟨28009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20894,.truncation 1⟩, ⟨21280,.neighbor⟩, ⟨22080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20894,.truncation 1⟩, ⟨22080,.neighbor⟩, ⟨22880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15351,16167)]
  | 1, true => [(16151,16167)]
  | _, _ => []

end Stage2153

namespace Stage2154

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15327,.truncation 2⟩, ⟨16143,.fallback⟩, ⟨27201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9390,.truncation 3⟩, ⟨21264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14149,.truncation 2⟩, ⟨15327,.neighbor⟩, ⟨16127,.truncation 2⟩, ⟨16143,.fallback⟩, ⟨28001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20878,.truncation 1⟩, ⟨21264,.neighbor⟩, ⟨22064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20878,.truncation 1⟩, ⟨22064,.neighbor⟩, ⟨22864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15327,16143)]
  | 1, true => [(16127,16143)]
  | _, _ => []

end Stage2154

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2153.overrides,Stage2153.pieces⟩,Stage2153.quadraticRuns⟩,Stage2153.fullRuns⟩, ⟨⟨⟨Stage2154.overrides,Stage2154.pieces⟩,Stage2154.quadraticRuns⟩,Stage2154.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2154 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6729 (ordinaryHeadBands% 6729,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2153 => ordinaryPackedHeadCaps% 6729,8
  | 2154 => ordinaryPackedHeadCaps% 6737,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2152 Rebate800OrdinaryScanPackedHeadReads2150To2152.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2152<headSlot k) (high : headSlot k≤2154) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2153 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2154 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2153=6729 by decide +kernel] at lower
  rw [show firstHeadScore 2154=6737 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6729≤k := lower.trans starts
  have beforeEnd : k<6745 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2152<slot) (high : slot≤2154) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2152 2154
    Rebate800OrdinaryScanPackedHeadReads2150To2152.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2152To2154

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2154To2156

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2155

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15303,.truncation 2⟩, ⟨16119,.fallback⟩, ⟨27193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9358,.truncation 3⟩, ⟨21248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14125,.truncation 2⟩, ⟨15303,.neighbor⟩, ⟨16103,.truncation 2⟩, ⟨16119,.fallback⟩, ⟨27993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20862,.truncation 1⟩, ⟨21248,.neighbor⟩, ⟨22048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20862,.truncation 1⟩, ⟨22048,.neighbor⟩, ⟨22848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15303,16119)]
  | 1, true => [(16103,16119)]
  | _, _ => []

end Stage2155

namespace Stage2156

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15279,.truncation 2⟩, ⟨16095,.fallback⟩, ⟨27185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9326,.truncation 3⟩, ⟨21232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14101,.truncation 2⟩, ⟨15279,.neighbor⟩, ⟨16079,.truncation 2⟩, ⟨16095,.fallback⟩, ⟨27985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20846,.truncation 1⟩, ⟨21232,.neighbor⟩, ⟨22032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20846,.truncation 1⟩, ⟨22032,.neighbor⟩, ⟨22832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15279,16095)]
  | 1, true => [(16079,16095)]
  | _, _ => []

end Stage2156

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2155.overrides,Stage2155.pieces⟩,Stage2155.quadraticRuns⟩,Stage2155.fullRuns⟩, ⟨⟨⟨Stage2156.overrides,Stage2156.pieces⟩,Stage2156.quadraticRuns⟩,Stage2156.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2156 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6745 (ordinaryHeadBands% 6745,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2155 => ordinaryPackedHeadCaps% 6745,8
  | 2156 => ordinaryPackedHeadCaps% 6753,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2154 Rebate800OrdinaryScanPackedHeadReads2152To2154.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2154<headSlot k) (high : headSlot k≤2156) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2155 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2156 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2155=6745 by decide +kernel] at lower
  rw [show firstHeadScore 2156=6753 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6745≤k := lower.trans starts
  have beforeEnd : k<6761 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2154<slot) (high : slot≤2156) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2154 2156
    Rebate800OrdinaryScanPackedHeadReads2152To2154.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2154To2156

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2156To2158

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2157

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15255,.truncation 2⟩, ⟨16071,.fallback⟩, ⟨27177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9294,.truncation 3⟩, ⟨21216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14077,.truncation 2⟩, ⟨15255,.neighbor⟩, ⟨16055,.truncation 2⟩, ⟨16071,.fallback⟩, ⟨27977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20830,.truncation 1⟩, ⟨21216,.neighbor⟩, ⟨22016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20830,.truncation 1⟩, ⟨22016,.neighbor⟩, ⟨22816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15255,16071)]
  | 1, true => [(16055,16071)]
  | _, _ => []

end Stage2157

namespace Stage2158

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15231,.truncation 2⟩, ⟨16047,.fallback⟩, ⟨27169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9262,.truncation 3⟩, ⟨21200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14053,.truncation 2⟩, ⟨15231,.neighbor⟩, ⟨16031,.truncation 2⟩, ⟨16047,.fallback⟩, ⟨27969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20814,.truncation 1⟩, ⟨21200,.neighbor⟩, ⟨22000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20814,.truncation 1⟩, ⟨22000,.neighbor⟩, ⟨22800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15231,16047)]
  | 1, true => [(16031,16047)]
  | _, _ => []

end Stage2158

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2157.overrides,Stage2157.pieces⟩,Stage2157.quadraticRuns⟩,Stage2157.fullRuns⟩, ⟨⟨⟨Stage2158.overrides,Stage2158.pieces⟩,Stage2158.quadraticRuns⟩,Stage2158.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2158 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6761 (ordinaryHeadBands% 6761,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2157 => ordinaryPackedHeadCaps% 6761,8
  | 2158 => ordinaryPackedHeadCaps% 6769,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2156 Rebate800OrdinaryScanPackedHeadReads2154To2156.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2156<headSlot k) (high : headSlot k≤2158) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2157 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2158 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2157=6761 by decide +kernel] at lower
  rw [show firstHeadScore 2158=6769 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6761≤k := lower.trans starts
  have beforeEnd : k<6777 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2156<slot) (high : slot≤2158) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2156 2158
    Rebate800OrdinaryScanPackedHeadReads2154To2156.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2156To2158

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2158To2160

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2159

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15207,.truncation 2⟩, ⟨16023,.fallback⟩, ⟨27161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9230,.truncation 3⟩, ⟨21184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14029,.truncation 2⟩, ⟨15207,.neighbor⟩, ⟨16007,.truncation 2⟩, ⟨16023,.fallback⟩, ⟨27961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20798,.truncation 1⟩, ⟨21184,.neighbor⟩, ⟨21984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20798,.truncation 1⟩, ⟨21984,.neighbor⟩, ⟨22784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15207,16023)]
  | 1, true => [(16007,16023)]
  | _, _ => []

end Stage2159

namespace Stage2160

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15183,.truncation 2⟩, ⟨15999,.fallback⟩, ⟨27153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9198,.truncation 3⟩, ⟨21168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14005,.truncation 2⟩, ⟨15183,.neighbor⟩, ⟨15983,.truncation 2⟩, ⟨15999,.fallback⟩, ⟨27953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20782,.truncation 1⟩, ⟨21168,.neighbor⟩, ⟨21968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20782,.truncation 1⟩, ⟨21968,.neighbor⟩, ⟨22768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15183,15999)]
  | 1, true => [(15983,15999)]
  | _, _ => []

end Stage2160

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2159.overrides,Stage2159.pieces⟩,Stage2159.quadraticRuns⟩,Stage2159.fullRuns⟩, ⟨⟨⟨Stage2160.overrides,Stage2160.pieces⟩,Stage2160.quadraticRuns⟩,Stage2160.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2160 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6777 (ordinaryHeadBands% 6777,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2159 => ordinaryPackedHeadCaps% 6777,8
  | 2160 => ordinaryPackedHeadCaps% 6785,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2158 Rebate800OrdinaryScanPackedHeadReads2156To2158.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2158<headSlot k) (high : headSlot k≤2160) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2159 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2160 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2159=6777 by decide +kernel] at lower
  rw [show firstHeadScore 2160=6785 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6777≤k := lower.trans starts
  have beforeEnd : k<6793 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2158<slot) (high : slot≤2160) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2158 2160
    Rebate800OrdinaryScanPackedHeadReads2156To2158.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2158To2160

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2160To2162

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2161

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15159,.truncation 2⟩, ⟨15975,.fallback⟩, ⟨27145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9166,.truncation 3⟩, ⟨21152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13981,.truncation 2⟩, ⟨15159,.neighbor⟩, ⟨15959,.truncation 2⟩, ⟨15975,.fallback⟩, ⟨27945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20766,.truncation 1⟩, ⟨21152,.neighbor⟩, ⟨21952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20766,.truncation 1⟩, ⟨21952,.neighbor⟩, ⟨22752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15159,15975)]
  | 1, true => [(15959,15975)]
  | _, _ => []

end Stage2161

namespace Stage2162

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15135,.truncation 2⟩, ⟨15951,.fallback⟩, ⟨27137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9134,.truncation 3⟩, ⟨21136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13957,.truncation 2⟩, ⟨15135,.neighbor⟩, ⟨15935,.truncation 2⟩, ⟨15951,.fallback⟩, ⟨27937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20750,.truncation 1⟩, ⟨21136,.neighbor⟩, ⟨21936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20750,.truncation 1⟩, ⟨21936,.neighbor⟩, ⟨22736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15135,15951)]
  | 1, true => [(15935,15951)]
  | _, _ => []

end Stage2162

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2161.overrides,Stage2161.pieces⟩,Stage2161.quadraticRuns⟩,Stage2161.fullRuns⟩, ⟨⟨⟨Stage2162.overrides,Stage2162.pieces⟩,Stage2162.quadraticRuns⟩,Stage2162.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2162 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6793 (ordinaryHeadBands% 6793,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2161 => ordinaryPackedHeadCaps% 6793,8
  | 2162 => ordinaryPackedHeadCaps% 6801,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2160 Rebate800OrdinaryScanPackedHeadReads2158To2160.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2160<headSlot k) (high : headSlot k≤2162) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2161 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2162 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2161=6793 by decide +kernel] at lower
  rw [show firstHeadScore 2162=6801 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6793≤k := lower.trans starts
  have beforeEnd : k<6809 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2160<slot) (high : slot≤2162) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2160 2162
    Rebate800OrdinaryScanPackedHeadReads2158To2160.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2160To2162

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2162To2164

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2163

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15111,.truncation 2⟩, ⟨15927,.fallback⟩, ⟨27129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9102,.truncation 3⟩, ⟨21120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13933,.truncation 2⟩, ⟨15111,.neighbor⟩, ⟨15911,.truncation 2⟩, ⟨15927,.fallback⟩, ⟨27929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20733,.truncation 1⟩, ⟨21120,.neighbor⟩, ⟨21920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20733,.truncation 1⟩, ⟨21920,.neighbor⟩, ⟨22720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15111,15927)]
  | 1, true => [(15911,15927)]
  | _, _ => []

end Stage2163

namespace Stage2164

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15087,.truncation 2⟩, ⟨15903,.fallback⟩, ⟨27121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9070,.truncation 3⟩, ⟨21104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13909,.truncation 2⟩, ⟨15087,.neighbor⟩, ⟨15887,.truncation 2⟩, ⟨15903,.fallback⟩, ⟨27921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20717,.truncation 1⟩, ⟨21104,.neighbor⟩, ⟨21904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20717,.truncation 1⟩, ⟨21904,.neighbor⟩, ⟨22704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15087,15903)]
  | 1, true => [(15887,15903)]
  | _, _ => []

end Stage2164

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2163.overrides,Stage2163.pieces⟩,Stage2163.quadraticRuns⟩,Stage2163.fullRuns⟩, ⟨⟨⟨Stage2164.overrides,Stage2164.pieces⟩,Stage2164.quadraticRuns⟩,Stage2164.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2164 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6809 (ordinaryHeadBands% 6809,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2163 => ordinaryPackedHeadCaps% 6809,8
  | 2164 => ordinaryPackedHeadCaps% 6817,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2162 Rebate800OrdinaryScanPackedHeadReads2160To2162.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2162<headSlot k) (high : headSlot k≤2164) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2163 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2164 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2163=6809 by decide +kernel] at lower
  rw [show firstHeadScore 2164=6817 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6809≤k := lower.trans starts
  have beforeEnd : k<6825 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2162<slot) (high : slot≤2164) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2162 2164
    Rebate800OrdinaryScanPackedHeadReads2160To2162.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2162To2164

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2164To2166

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2165

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15063,.truncation 2⟩, ⟨15879,.fallback⟩, ⟨27113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9038,.truncation 3⟩, ⟨21088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13885,.truncation 2⟩, ⟨15063,.neighbor⟩, ⟨15863,.truncation 2⟩, ⟨15879,.fallback⟩, ⟨27913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20701,.truncation 1⟩, ⟨21088,.neighbor⟩, ⟨21888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20701,.truncation 1⟩, ⟨21888,.neighbor⟩, ⟨22688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15063,15879)]
  | 1, true => [(15863,15879)]
  | _, _ => []

end Stage2165

namespace Stage2166

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15039,.truncation 2⟩, ⟨15855,.fallback⟩, ⟨27105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9006,.truncation 3⟩, ⟨21072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13861,.truncation 2⟩, ⟨15039,.neighbor⟩, ⟨15839,.truncation 2⟩, ⟨15855,.fallback⟩, ⟨27905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20685,.truncation 1⟩, ⟨21072,.neighbor⟩, ⟨21872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20685,.truncation 1⟩, ⟨21872,.neighbor⟩, ⟨22672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15039,15855)]
  | 1, true => [(15839,15855)]
  | _, _ => []

end Stage2166

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2165.overrides,Stage2165.pieces⟩,Stage2165.quadraticRuns⟩,Stage2165.fullRuns⟩, ⟨⟨⟨Stage2166.overrides,Stage2166.pieces⟩,Stage2166.quadraticRuns⟩,Stage2166.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2166 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6825 (ordinaryHeadBands% 6825,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2165 => ordinaryPackedHeadCaps% 6825,8
  | 2166 => ordinaryPackedHeadCaps% 6833,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2164 Rebate800OrdinaryScanPackedHeadReads2162To2164.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2164<headSlot k) (high : headSlot k≤2166) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2165 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2166 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2165=6825 by decide +kernel] at lower
  rw [show firstHeadScore 2166=6833 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6825≤k := lower.trans starts
  have beforeEnd : k<6841 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2164<slot) (high : slot≤2166) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2164 2166
    Rebate800OrdinaryScanPackedHeadReads2162To2164.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2164To2166

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2166To2168

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2167

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15015,.truncation 2⟩, ⟨15831,.fallback⟩, ⟨27097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8974,.truncation 3⟩, ⟨21056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13837,.truncation 2⟩, ⟨15015,.neighbor⟩, ⟨15815,.truncation 2⟩, ⟨15831,.fallback⟩, ⟨27897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20669,.truncation 1⟩, ⟨21056,.neighbor⟩, ⟨21856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20669,.truncation 1⟩, ⟨21856,.neighbor⟩, ⟨22656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15015,15831)]
  | 1, true => [(15815,15831)]
  | _, _ => []

end Stage2167

namespace Stage2168

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14991,.truncation 2⟩, ⟨15807,.fallback⟩, ⟨27089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8942,.truncation 3⟩, ⟨21040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13813,.truncation 2⟩, ⟨14991,.neighbor⟩, ⟨15791,.truncation 2⟩, ⟨15807,.fallback⟩, ⟨27889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20653,.truncation 1⟩, ⟨21040,.neighbor⟩, ⟨21840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20653,.truncation 1⟩, ⟨21840,.neighbor⟩, ⟨22640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14991,15807)]
  | 1, true => [(15791,15807)]
  | _, _ => []

end Stage2168

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2167.overrides,Stage2167.pieces⟩,Stage2167.quadraticRuns⟩,Stage2167.fullRuns⟩, ⟨⟨⟨Stage2168.overrides,Stage2168.pieces⟩,Stage2168.quadraticRuns⟩,Stage2168.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2168.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6841 (ordinaryHeadBands% 6841,16)

private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
  | 2167 => ordinaryPackedHeadCaps% 6841,8
  | 2168 => ordinaryPackedHeadCaps% 6849,8
  | _ => ⟨0,0,0,0⟩

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

theorem checked : scanReadsFullQuadratic reads 2166 Rebate800OrdinaryScanPackedHeadReads2164To2166.packed plans=some endpoint :=
  ordinaryStateReceipt% "ordinary scan" endpoint



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2166<headSlot k) (high : headSlot k≤2168) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2167 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2168 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2167=6841 by decide +kernel] at lower
  rw [show firstHeadScore 2168=6849 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6841≤k := lower.trans starts
  have beforeEnd : k<6857 := by omega
  interval_cases k <;> decide +kernel

private theorem coveredCaps (slot : ℕ) (low : 2166<slot) (high : slot≤2168) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

theorem block : Rebate800StageReads.CertifiedBlock 25000 2166 2168
    Rebate800OrdinaryScanPackedHeadReads2164To2166.packed packed :=
  Rebate800StageReads.certified_block_packed_head checked coveredCaps coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadReads2166To2168

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadBatch2136To2168

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2136 2168 Rebate800OrdinaryBoundary2136.packed Rebate800OrdinaryBoundary2168.packed :=
  (((((((((((((((Rebate800OrdinaryScanPackedHeadReads2136To2138.block).append Rebate800OrdinaryScanPackedHeadReads2138To2140.block).append Rebate800OrdinaryScanPackedHeadReads2140To2142.block).append Rebate800OrdinaryScanPackedHeadReads2142To2144.block).append Rebate800OrdinaryScanPackedHeadReads2144To2146.block).append Rebate800OrdinaryScanPackedHeadReads2146To2148.block).append Rebate800OrdinaryScanPackedHeadReads2148To2150.block).append Rebate800OrdinaryScanPackedHeadReads2150To2152.block).append Rebate800OrdinaryScanPackedHeadReads2152To2154.block).append Rebate800OrdinaryScanPackedHeadReads2154To2156.block).append Rebate800OrdinaryScanPackedHeadReads2156To2158.block).append Rebate800OrdinaryScanPackedHeadReads2158To2160.block).append Rebate800OrdinaryScanPackedHeadReads2160To2162.block).append Rebate800OrdinaryScanPackedHeadReads2162To2164.block).append Rebate800OrdinaryScanPackedHeadReads2164To2166.block).append Rebate800OrdinaryScanPackedHeadReads2166To2168.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanPackedHeadBatch2136To2168
