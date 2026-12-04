import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1960
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1992

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1960To1962

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1961

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30545,31341)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8153,.truncation 4⟩, ⟨18147,.truncation 2⟩, ⟨19755,.fallback⟩, ⟨28141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13150,.truncation 3⟩, ⟨23144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16968,.truncation 2⟩, ⟨18147,.neighbor⟩, ⟨18947,.truncation 2⟩, ⟨19755,.fallback⟩, ⟨28941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13950,.truncation 3⟩, ⟨22761,.truncation 1⟩, ⟨23144,.neighbor⟩, ⟨23944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18947,.neighbor⟩, ⟨19747,.truncation 2⟩, ⟨19755,.fallback⟩, ⟨29741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22761,.truncation 1⟩, ⟨23944,.neighbor⟩, ⟨24744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24744,.neighbor⟩, ⟨25544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18147,19755)]
  | 1, true => [(18947,19755)]
  | 2, true => [(19747,19755)]
  | _, _ => []

end Stage1961

namespace Stage1962

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30541,31337)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8133,.truncation 4⟩, ⟨18135,.truncation 2⟩, ⟨19743,.fallback⟩, ⟨28137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13134,.truncation 3⟩, ⟨23136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16956,.truncation 2⟩, ⟨18135,.neighbor⟩, ⟨18935,.truncation 2⟩, ⟨19743,.fallback⟩, ⟨28937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13934,.truncation 3⟩, ⟨22753,.truncation 1⟩, ⟨23136,.neighbor⟩, ⟨23936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18935,.neighbor⟩, ⟨19735,.truncation 2⟩, ⟨19743,.fallback⟩, ⟨29737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22753,.truncation 1⟩, ⟨23936,.neighbor⟩, ⟨24736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24736,.neighbor⟩, ⟨25536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18135,19743)]
  | 1, true => [(18935,19743)]
  | 2, true => [(19735,19743)]
  | _, _ => []

end Stage1962

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1961.overrides,Stage1961.pieces⟩,Stage1961.quadraticRuns⟩,Stage1961.fullRuns⟩, ⟨⟨⟨Stage1962.overrides,Stage1962.pieces⟩,Stage1962.quadraticRuns⟩,Stage1962.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1962 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5797 (ordinaryHeadBands% 5797,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1960 Rebate800OrdinaryBoundary1960.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1960<headSlot k) (high : headSlot k≤1962) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1961 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1962 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1961=5797 by decide +kernel] at lower
  rw [show firstHeadScore 1962=5801 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5797≤k := lower.trans starts
  have beforeEnd : k<5809 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1960 1962
    Rebate800OrdinaryBoundary1960.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1960To1962

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1962To1963

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1963

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30537,31333)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8113,.truncation 4⟩, ⟨18123,.truncation 2⟩, ⟨19731,.fallback⟩, ⟨28133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13118,.truncation 3⟩, ⟨23128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16944,.truncation 2⟩, ⟨18123,.neighbor⟩, ⟨18923,.truncation 2⟩, ⟨19731,.fallback⟩, ⟨28933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13918,.truncation 3⟩, ⟨22745,.truncation 1⟩, ⟨23128,.neighbor⟩, ⟨23928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18923,.neighbor⟩, ⟨19723,.truncation 2⟩, ⟨19731,.fallback⟩, ⟨29733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22745,.truncation 1⟩, ⟨23928,.neighbor⟩, ⟨24728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24728,.neighbor⟩, ⟨25528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18123,19731)]
  | 1, true => [(18923,19731)]
  | 2, true => [(19723,19731)]
  | _, _ => []

end Stage1963

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1963.overrides,Stage1963.pieces⟩,Stage1963.quadraticRuns⟩,Stage1963.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1963 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5805 (ordinaryHeadBands% 5805,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1962 Rebate800OrdinaryScanReads1960To1962.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1962<headSlot k) (high : headSlot k≤1963) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1963 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1963 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1963=5805 by decide +kernel] at lower
  rw [show firstHeadScore 1963=5805 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5805≤k := lower.trans starts
  have beforeEnd : k<5813 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1962 1963
    Rebate800OrdinaryScanReads1960To1962.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1962To1963

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1963To1964

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1964

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30533,31329)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8093,.truncation 4⟩, ⟨18111,.truncation 2⟩, ⟨19719,.fallback⟩, ⟨28129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13102,.truncation 3⟩, ⟨23120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16932,.truncation 2⟩, ⟨18111,.neighbor⟩, ⟨18911,.truncation 2⟩, ⟨19719,.fallback⟩, ⟨28929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13902,.truncation 3⟩, ⟨22737,.truncation 1⟩, ⟨23120,.neighbor⟩, ⟨23920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18911,.neighbor⟩, ⟨19711,.truncation 2⟩, ⟨19719,.fallback⟩, ⟨29729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22737,.truncation 1⟩, ⟨23920,.neighbor⟩, ⟨24720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24720,.neighbor⟩, ⟨25520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18111,19719)]
  | 1, true => [(18911,19719)]
  | 2, true => [(19711,19719)]
  | _, _ => []

end Stage1964

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1964.overrides,Stage1964.pieces⟩,Stage1964.quadraticRuns⟩,Stage1964.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1964 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5809 (ordinaryHeadBands% 5809,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1963 Rebate800OrdinaryScanReads1962To1963.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1963<headSlot k) (high : headSlot k≤1964) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1964 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1964 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1964=5809 by decide +kernel] at lower
  rw [show firstHeadScore 1964=5809 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5809≤k := lower.trans starts
  have beforeEnd : k<5817 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1963 1964
    Rebate800OrdinaryScanReads1962To1963.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1963To1964

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1964To1965

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1965

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30529,31325)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8073,.truncation 4⟩, ⟨18099,.truncation 2⟩, ⟨19707,.fallback⟩, ⟨28125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13086,.truncation 3⟩, ⟨23112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16920,.truncation 2⟩, ⟨18099,.neighbor⟩, ⟨18899,.truncation 2⟩, ⟨19707,.fallback⟩, ⟨28925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13886,.truncation 3⟩, ⟨22729,.truncation 1⟩, ⟨23112,.neighbor⟩, ⟨23912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18899,.neighbor⟩, ⟨19699,.truncation 2⟩, ⟨19707,.fallback⟩, ⟨29725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22729,.truncation 1⟩, ⟨23912,.neighbor⟩, ⟨24712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24712,.neighbor⟩, ⟨25512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18099,19707)]
  | 1, true => [(18899,19707)]
  | 2, true => [(19699,19707)]
  | _, _ => []

end Stage1965

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1965.overrides,Stage1965.pieces⟩,Stage1965.quadraticRuns⟩,Stage1965.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1965 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5813 (ordinaryHeadBands% 5813,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1964 Rebate800OrdinaryScanReads1963To1964.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1964<headSlot k) (high : headSlot k≤1965) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1965 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1965 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1965=5813 by decide +kernel] at lower
  rw [show firstHeadScore 1965=5813 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5813≤k := lower.trans starts
  have beforeEnd : k<5821 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1964 1965
    Rebate800OrdinaryScanReads1963To1964.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1964To1965

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1965To1966

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1966

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30525,31321)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8053,.truncation 4⟩, ⟨18087,.truncation 2⟩, ⟨19695,.fallback⟩, ⟨28121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13070,.truncation 3⟩, ⟨23104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16908,.truncation 2⟩, ⟨18087,.neighbor⟩, ⟨18887,.truncation 2⟩, ⟨19695,.fallback⟩, ⟨28921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13870,.truncation 3⟩, ⟨22721,.truncation 1⟩, ⟨23104,.neighbor⟩, ⟨23904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18887,.neighbor⟩, ⟨19687,.truncation 2⟩, ⟨19695,.fallback⟩, ⟨29721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22721,.truncation 1⟩, ⟨23904,.neighbor⟩, ⟨24704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24704,.neighbor⟩, ⟨25504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18087,19695)]
  | 1, true => [(18887,19695)]
  | 2, true => [(19687,19695)]
  | _, _ => []

end Stage1966

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1966.overrides,Stage1966.pieces⟩,Stage1966.quadraticRuns⟩,Stage1966.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1966 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5817 (ordinaryHeadBands% 5817,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1965 Rebate800OrdinaryScanReads1964To1965.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1965<headSlot k) (high : headSlot k≤1966) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1966 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1966 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1966=5817 by decide +kernel] at lower
  rw [show firstHeadScore 1966=5817 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5817≤k := lower.trans starts
  have beforeEnd : k<5825 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1965 1966
    Rebate800OrdinaryScanReads1964To1965.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1965To1966

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1966To1968

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1967

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30521,31317)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8033,.truncation 4⟩, ⟨18075,.truncation 2⟩, ⟨19683,.fallback⟩, ⟨28117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13054,.truncation 3⟩, ⟨23096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16896,.truncation 2⟩, ⟨18075,.neighbor⟩, ⟨18875,.truncation 2⟩, ⟨19683,.fallback⟩, ⟨28917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13854,.truncation 3⟩, ⟨22713,.truncation 1⟩, ⟨23096,.neighbor⟩, ⟨23896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18875,.neighbor⟩, ⟨19675,.truncation 2⟩, ⟨19683,.fallback⟩, ⟨29717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22713,.truncation 1⟩, ⟨23896,.neighbor⟩, ⟨24696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24696,.neighbor⟩, ⟨25496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18075,19683)]
  | 1, true => [(18875,19683)]
  | 2, true => [(19675,19683)]
  | _, _ => []

end Stage1967

namespace Stage1968

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30517,31313)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8013,.truncation 4⟩, ⟨18063,.truncation 2⟩, ⟨19671,.fallback⟩, ⟨28113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13038,.truncation 3⟩, ⟨23088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16884,.truncation 2⟩, ⟨18063,.neighbor⟩, ⟨18863,.truncation 2⟩, ⟨19671,.fallback⟩, ⟨28913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13838,.truncation 3⟩, ⟨22705,.truncation 1⟩, ⟨23088,.neighbor⟩, ⟨23888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18863,.neighbor⟩, ⟨19663,.truncation 2⟩, ⟨19671,.fallback⟩, ⟨29713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22705,.truncation 1⟩, ⟨23888,.neighbor⟩, ⟨24688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24688,.neighbor⟩, ⟨25488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18063,19671)]
  | 1, true => [(18863,19671)]
  | 2, true => [(19663,19671)]
  | _, _ => []

end Stage1968

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1967.overrides,Stage1967.pieces⟩,Stage1967.quadraticRuns⟩,Stage1967.fullRuns⟩, ⟨⟨⟨Stage1968.overrides,Stage1968.pieces⟩,Stage1968.quadraticRuns⟩,Stage1968.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1968 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5821 (ordinaryHeadBands% 5821,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1966 Rebate800OrdinaryScanReads1965To1966.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1966<headSlot k) (high : headSlot k≤1968) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1967 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1968 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1967=5821 by decide +kernel] at lower
  rw [show firstHeadScore 1968=5825 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5821≤k := lower.trans starts
  have beforeEnd : k<5833 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1966 1968
    Rebate800OrdinaryScanReads1965To1966.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1966To1968

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1968To1969

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1969

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30513,31309)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7993,.truncation 4⟩, ⟨18051,.truncation 2⟩, ⟨19659,.fallback⟩, ⟨28109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13022,.truncation 3⟩, ⟨23080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16872,.truncation 2⟩, ⟨18051,.neighbor⟩, ⟨18851,.truncation 2⟩, ⟨19659,.fallback⟩, ⟨28909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13822,.truncation 3⟩, ⟨22696,.truncation 1⟩, ⟨23080,.neighbor⟩, ⟨23880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18851,.neighbor⟩, ⟨19651,.truncation 2⟩, ⟨19659,.fallback⟩, ⟨29709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22696,.truncation 1⟩, ⟨23880,.neighbor⟩, ⟨24680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24680,.neighbor⟩, ⟨25480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18051,19659)]
  | 1, true => [(18851,19659)]
  | 2, true => [(19651,19659)]
  | _, _ => []

end Stage1969

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1969.overrides,Stage1969.pieces⟩,Stage1969.quadraticRuns⟩,Stage1969.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1969 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5829 (ordinaryHeadBands% 5829,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1968 Rebate800OrdinaryScanReads1966To1968.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1968<headSlot k) (high : headSlot k≤1969) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1969 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1969 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1969=5829 by decide +kernel] at lower
  rw [show firstHeadScore 1969=5829 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5829≤k := lower.trans starts
  have beforeEnd : k<5837 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1968 1969
    Rebate800OrdinaryScanReads1966To1968.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1968To1969

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1969To1970

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1970

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30509,31305)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7973,.truncation 4⟩, ⟨18039,.truncation 2⟩, ⟨19647,.fallback⟩, ⟨28105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13006,.truncation 3⟩, ⟨23072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16860,.truncation 2⟩, ⟨18039,.neighbor⟩, ⟨18839,.truncation 2⟩, ⟨19647,.fallback⟩, ⟨28905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13806,.truncation 3⟩, ⟨22688,.truncation 1⟩, ⟨23072,.neighbor⟩, ⟨23872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18839,.neighbor⟩, ⟨19639,.truncation 2⟩, ⟨19647,.fallback⟩, ⟨29705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22688,.truncation 1⟩, ⟨23872,.neighbor⟩, ⟨24672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24672,.neighbor⟩, ⟨25472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18039,19647)]
  | 1, true => [(18839,19647)]
  | 2, true => [(19639,19647)]
  | _, _ => []

end Stage1970

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1970.overrides,Stage1970.pieces⟩,Stage1970.quadraticRuns⟩,Stage1970.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1970 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5833 (ordinaryHeadBands% 5833,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1969 Rebate800OrdinaryScanReads1968To1969.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1969<headSlot k) (high : headSlot k≤1970) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1970 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1970 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1970=5833 by decide +kernel] at lower
  rw [show firstHeadScore 1970=5833 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5833≤k := lower.trans starts
  have beforeEnd : k<5841 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1969 1970
    Rebate800OrdinaryScanReads1968To1969.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1969To1970

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1970To1972

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1971

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30505,31301)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7953,.truncation 4⟩, ⟨18027,.truncation 2⟩, ⟨19635,.fallback⟩, ⟨28101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12990,.truncation 3⟩, ⟨23064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16848,.truncation 2⟩, ⟨18027,.neighbor⟩, ⟨18827,.truncation 2⟩, ⟨19635,.fallback⟩, ⟨28901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13790,.truncation 3⟩, ⟨22680,.truncation 1⟩, ⟨23064,.neighbor⟩, ⟨23864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18827,.neighbor⟩, ⟨19627,.truncation 2⟩, ⟨19635,.fallback⟩, ⟨29701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22680,.truncation 1⟩, ⟨23864,.neighbor⟩, ⟨24664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24664,.neighbor⟩, ⟨25464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18027,19635)]
  | 1, true => [(18827,19635)]
  | 2, true => [(19627,19635)]
  | _, _ => []

end Stage1971

namespace Stage1972

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30501,31297)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7933,.truncation 4⟩, ⟨18015,.truncation 2⟩, ⟨19623,.fallback⟩, ⟨28097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12974,.truncation 3⟩, ⟨23056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16836,.truncation 2⟩, ⟨18015,.neighbor⟩, ⟨18815,.truncation 2⟩, ⟨19623,.fallback⟩, ⟨28897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13774,.truncation 3⟩, ⟨22672,.truncation 1⟩, ⟨23056,.neighbor⟩, ⟨23856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18815,.neighbor⟩, ⟨19615,.truncation 2⟩, ⟨19623,.fallback⟩, ⟨29697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22672,.truncation 1⟩, ⟨23856,.neighbor⟩, ⟨24656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24656,.neighbor⟩, ⟨25456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18015,19623)]
  | 1, true => [(18815,19623)]
  | 2, true => [(19615,19623)]
  | _, _ => []

end Stage1972

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1971.overrides,Stage1971.pieces⟩,Stage1971.quadraticRuns⟩,Stage1971.fullRuns⟩, ⟨⟨⟨Stage1972.overrides,Stage1972.pieces⟩,Stage1972.quadraticRuns⟩,Stage1972.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1972 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5837 (ordinaryHeadBands% 5837,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1970 Rebate800OrdinaryScanReads1969To1970.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1970<headSlot k) (high : headSlot k≤1972) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1971 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1972 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1971=5837 by decide +kernel] at lower
  rw [show firstHeadScore 1972=5841 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5837≤k := lower.trans starts
  have beforeEnd : k<5849 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1970 1972
    Rebate800OrdinaryScanReads1969To1970.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1970To1972

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1972To1973

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1973

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30497,31293)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7913,.truncation 4⟩, ⟨18003,.truncation 2⟩, ⟨19611,.fallback⟩, ⟨28093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12958,.truncation 3⟩, ⟨23048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16824,.truncation 2⟩, ⟨18003,.neighbor⟩, ⟨18803,.truncation 2⟩, ⟨19611,.fallback⟩, ⟨28893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13758,.truncation 3⟩, ⟨22664,.truncation 1⟩, ⟨23048,.neighbor⟩, ⟨23848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18803,.neighbor⟩, ⟨19603,.truncation 2⟩, ⟨19611,.fallback⟩, ⟨29693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22664,.truncation 1⟩, ⟨23848,.neighbor⟩, ⟨24648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24648,.neighbor⟩, ⟨25448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18003,19611)]
  | 1, true => [(18803,19611)]
  | 2, true => [(19603,19611)]
  | _, _ => []

end Stage1973

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1973.overrides,Stage1973.pieces⟩,Stage1973.quadraticRuns⟩,Stage1973.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1973 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5845 (ordinaryHeadBands% 5845,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1972 Rebate800OrdinaryScanReads1970To1972.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1972<headSlot k) (high : headSlot k≤1973) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1973 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1973 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1973=5845 by decide +kernel] at lower
  rw [show firstHeadScore 1973=5845 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5845≤k := lower.trans starts
  have beforeEnd : k<5853 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1972 1973
    Rebate800OrdinaryScanReads1970To1972.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1972To1973

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1973To1974

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1974

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30493,31289)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7893,.truncation 4⟩, ⟨17991,.truncation 2⟩, ⟨19599,.fallback⟩, ⟨28089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12942,.truncation 3⟩, ⟨23040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16812,.truncation 2⟩, ⟨17991,.neighbor⟩, ⟨18791,.truncation 2⟩, ⟨19599,.fallback⟩, ⟨28889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13742,.truncation 3⟩, ⟨22656,.truncation 1⟩, ⟨23040,.neighbor⟩, ⟨23840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18791,.neighbor⟩, ⟨19591,.truncation 2⟩, ⟨19599,.fallback⟩, ⟨29689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22656,.truncation 1⟩, ⟨23840,.neighbor⟩, ⟨24640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24640,.neighbor⟩, ⟨25440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17991,19599)]
  | 1, true => [(18791,19599)]
  | 2, true => [(19591,19599)]
  | _, _ => []

end Stage1974

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1974.overrides,Stage1974.pieces⟩,Stage1974.quadraticRuns⟩,Stage1974.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1974 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5849 (ordinaryHeadBands% 5849,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1973 Rebate800OrdinaryScanReads1972To1973.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1973<headSlot k) (high : headSlot k≤1974) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1974 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1974 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1974=5849 by decide +kernel] at lower
  rw [show firstHeadScore 1974=5849 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5849≤k := lower.trans starts
  have beforeEnd : k<5857 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1973 1974
    Rebate800OrdinaryScanReads1972To1973.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1973To1974

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1974To1976

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1975

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30489,31285)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7873,.truncation 4⟩, ⟨17979,.truncation 2⟩, ⟨19587,.fallback⟩, ⟨28085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12926,.truncation 3⟩, ⟨23032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16800,.truncation 2⟩, ⟨17979,.neighbor⟩, ⟨18779,.truncation 2⟩, ⟨19587,.fallback⟩, ⟨28885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13726,.truncation 3⟩, ⟨22648,.truncation 1⟩, ⟨23032,.neighbor⟩, ⟨23832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18779,.neighbor⟩, ⟨19579,.truncation 2⟩, ⟨19587,.fallback⟩, ⟨29685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22648,.truncation 1⟩, ⟨23832,.neighbor⟩, ⟨24632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24632,.neighbor⟩, ⟨25432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17979,19587)]
  | 1, true => [(18779,19587)]
  | 2, true => [(19579,19587)]
  | _, _ => []

end Stage1975

namespace Stage1976

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30485,31281)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7853,.truncation 4⟩, ⟨17967,.truncation 2⟩, ⟨19575,.fallback⟩, ⟨28081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12910,.truncation 3⟩, ⟨23024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16788,.truncation 2⟩, ⟨17967,.neighbor⟩, ⟨18767,.truncation 2⟩, ⟨19575,.fallback⟩, ⟨28881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13710,.truncation 3⟩, ⟨22640,.truncation 1⟩, ⟨23024,.neighbor⟩, ⟨23824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18767,.neighbor⟩, ⟨19567,.truncation 2⟩, ⟨19575,.fallback⟩, ⟨29681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22640,.truncation 1⟩, ⟨23824,.neighbor⟩, ⟨24624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24624,.neighbor⟩, ⟨25424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17967,19575)]
  | 1, true => [(18767,19575)]
  | 2, true => [(19567,19575)]
  | _, _ => []

end Stage1976

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1975.overrides,Stage1975.pieces⟩,Stage1975.quadraticRuns⟩,Stage1975.fullRuns⟩, ⟨⟨⟨Stage1976.overrides,Stage1976.pieces⟩,Stage1976.quadraticRuns⟩,Stage1976.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1976 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5853 (ordinaryHeadBands% 5853,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1974 Rebate800OrdinaryScanReads1973To1974.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1974<headSlot k) (high : headSlot k≤1976) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1975 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1976 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1975=5853 by decide +kernel] at lower
  rw [show firstHeadScore 1976=5857 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5853≤k := lower.trans starts
  have beforeEnd : k<5865 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1974 1976
    Rebate800OrdinaryScanReads1973To1974.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1974To1976

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1976To1978

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1977

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30481,31277)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7833,.truncation 4⟩, ⟨17955,.truncation 2⟩, ⟨19563,.fallback⟩, ⟨28077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12894,.truncation 3⟩, ⟨23016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16776,.truncation 2⟩, ⟨17955,.neighbor⟩, ⟨18755,.truncation 2⟩, ⟨19563,.fallback⟩, ⟨28877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13694,.truncation 3⟩, ⟨22632,.truncation 1⟩, ⟨23016,.neighbor⟩, ⟨23816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18755,.neighbor⟩, ⟨19555,.truncation 2⟩, ⟨19563,.fallback⟩, ⟨29677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22632,.truncation 1⟩, ⟨23816,.neighbor⟩, ⟨24616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24616,.neighbor⟩, ⟨25416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17955,19563)]
  | 1, true => [(18755,19563)]
  | 2, true => [(19555,19563)]
  | _, _ => []

end Stage1977

namespace Stage1978

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30477,31273)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7813,.truncation 4⟩, ⟨17943,.truncation 2⟩, ⟨19551,.fallback⟩, ⟨28073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12878,.truncation 3⟩, ⟨23008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16764,.truncation 2⟩, ⟨17943,.neighbor⟩, ⟨18743,.truncation 2⟩, ⟨19551,.fallback⟩, ⟨28873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13678,.truncation 3⟩, ⟨22624,.truncation 1⟩, ⟨23008,.neighbor⟩, ⟨23808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18743,.neighbor⟩, ⟨19543,.truncation 2⟩, ⟨19551,.fallback⟩, ⟨29673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22624,.truncation 1⟩, ⟨23808,.neighbor⟩, ⟨24608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24608,.neighbor⟩, ⟨25408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17943,19551)]
  | 1, true => [(18743,19551)]
  | 2, true => [(19543,19551)]
  | _, _ => []

end Stage1978

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1977.overrides,Stage1977.pieces⟩,Stage1977.quadraticRuns⟩,Stage1977.fullRuns⟩, ⟨⟨⟨Stage1978.overrides,Stage1978.pieces⟩,Stage1978.quadraticRuns⟩,Stage1978.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1978 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5861 (ordinaryHeadBands% 5861,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1976 Rebate800OrdinaryScanReads1974To1976.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1976<headSlot k) (high : headSlot k≤1978) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1977 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1978 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1977=5861 by decide +kernel] at lower
  rw [show firstHeadScore 1978=5865 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5861≤k := lower.trans starts
  have beforeEnd : k<5873 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1976 1978
    Rebate800OrdinaryScanReads1974To1976.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1976To1978

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1978To1979

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1979

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30473,31269)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7793,.truncation 4⟩, ⟨17931,.truncation 2⟩, ⟨19539,.fallback⟩, ⟨28069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12862,.truncation 3⟩, ⟨23000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16752,.truncation 2⟩, ⟨17931,.neighbor⟩, ⟨18731,.truncation 2⟩, ⟨19539,.fallback⟩, ⟨28869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13662,.truncation 3⟩, ⟨22616,.truncation 1⟩, ⟨23000,.neighbor⟩, ⟨23800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18731,.neighbor⟩, ⟨19531,.truncation 2⟩, ⟨19539,.fallback⟩, ⟨29669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22616,.truncation 1⟩, ⟨23800,.neighbor⟩, ⟨24600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24600,.neighbor⟩, ⟨25400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17931,19539)]
  | 1, true => [(18731,19539)]
  | 2, true => [(19531,19539)]
  | _, _ => []

end Stage1979

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1979.overrides,Stage1979.pieces⟩,Stage1979.quadraticRuns⟩,Stage1979.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1979 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5869 (ordinaryHeadBands% 5869,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1978 Rebate800OrdinaryScanReads1976To1978.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1978<headSlot k) (high : headSlot k≤1979) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1979 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1979 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1979=5869 by decide +kernel] at lower
  rw [show firstHeadScore 1979=5869 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5869≤k := lower.trans starts
  have beforeEnd : k<5877 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1978 1979
    Rebate800OrdinaryScanReads1976To1978.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1978To1979

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1979To1980

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1980

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30469,31265)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7773,.truncation 4⟩, ⟨17919,.truncation 2⟩, ⟨19527,.fallback⟩, ⟨28065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12846,.truncation 3⟩, ⟨22992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16740,.truncation 2⟩, ⟨17919,.neighbor⟩, ⟨18719,.truncation 2⟩, ⟨19527,.fallback⟩, ⟨28865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13646,.truncation 3⟩, ⟨22608,.truncation 1⟩, ⟨22992,.neighbor⟩, ⟨23792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18719,.neighbor⟩, ⟨19519,.truncation 2⟩, ⟨19527,.fallback⟩, ⟨29665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22608,.truncation 1⟩, ⟨23792,.neighbor⟩, ⟨24592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24592,.neighbor⟩, ⟨25392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17919,19527)]
  | 1, true => [(18719,19527)]
  | 2, true => [(19519,19527)]
  | _, _ => []

end Stage1980

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1980.overrides,Stage1980.pieces⟩,Stage1980.quadraticRuns⟩,Stage1980.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1980 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5873 (ordinaryHeadBands% 5873,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1979 Rebate800OrdinaryScanReads1978To1979.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1979<headSlot k) (high : headSlot k≤1980) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1980 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1980 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1980=5873 by decide +kernel] at lower
  rw [show firstHeadScore 1980=5873 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5873≤k := lower.trans starts
  have beforeEnd : k<5881 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1979 1980
    Rebate800OrdinaryScanReads1978To1979.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1979To1980

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1980To1981

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1981

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30465,31261)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7753,.truncation 4⟩, ⟨17907,.truncation 2⟩, ⟨19515,.fallback⟩, ⟨28061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12830,.truncation 3⟩, ⟨22984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16728,.truncation 2⟩, ⟨17907,.neighbor⟩, ⟨18707,.truncation 2⟩, ⟨19515,.fallback⟩, ⟨28861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13630,.truncation 3⟩, ⟨22600,.truncation 1⟩, ⟨22984,.neighbor⟩, ⟨23784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18707,.neighbor⟩, ⟨19507,.truncation 2⟩, ⟨19515,.fallback⟩, ⟨29661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22600,.truncation 1⟩, ⟨23784,.neighbor⟩, ⟨24584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24584,.neighbor⟩, ⟨25384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17907,19515)]
  | 1, true => [(18707,19515)]
  | 2, true => [(19507,19515)]
  | _, _ => []

end Stage1981

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1981.overrides,Stage1981.pieces⟩,Stage1981.quadraticRuns⟩,Stage1981.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1981 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5877 (ordinaryHeadBands% 5877,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1980 Rebate800OrdinaryScanReads1979To1980.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1980<headSlot k) (high : headSlot k≤1981) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1981 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1981 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1981=5877 by decide +kernel] at lower
  rw [show firstHeadScore 1981=5877 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5877≤k := lower.trans starts
  have beforeEnd : k<5885 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1980 1981
    Rebate800OrdinaryScanReads1979To1980.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1980To1981

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1981To1982

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1982

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30461,31257)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7733,.truncation 4⟩, ⟨17895,.truncation 2⟩, ⟨19503,.fallback⟩, ⟨28057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12814,.truncation 3⟩, ⟨22976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16716,.truncation 2⟩, ⟨17895,.neighbor⟩, ⟨18695,.truncation 2⟩, ⟨19503,.fallback⟩, ⟨28857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13614,.truncation 3⟩, ⟨22592,.truncation 1⟩, ⟨22976,.neighbor⟩, ⟨23776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18695,.neighbor⟩, ⟨19495,.truncation 2⟩, ⟨19503,.fallback⟩, ⟨29657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22592,.truncation 1⟩, ⟨23776,.neighbor⟩, ⟨24576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24576,.neighbor⟩, ⟨25376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17895,19503)]
  | 1, true => [(18695,19503)]
  | 2, true => [(19495,19503)]
  | _, _ => []

end Stage1982

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1982.overrides,Stage1982.pieces⟩,Stage1982.quadraticRuns⟩,Stage1982.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1982 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5881 (ordinaryHeadBands% 5881,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1981 Rebate800OrdinaryScanReads1980To1981.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1981<headSlot k) (high : headSlot k≤1982) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1982 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1982 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1982=5881 by decide +kernel] at lower
  rw [show firstHeadScore 1982=5881 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5881≤k := lower.trans starts
  have beforeEnd : k<5889 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1981 1982
    Rebate800OrdinaryScanReads1980To1981.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1981To1982

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1982To1984

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1983

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30457,31253)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7713,.truncation 4⟩, ⟨17883,.truncation 2⟩, ⟨19491,.fallback⟩, ⟨28053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12798,.truncation 3⟩, ⟨22968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16704,.truncation 2⟩, ⟨17883,.neighbor⟩, ⟨18683,.truncation 2⟩, ⟨19491,.fallback⟩, ⟨28853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13598,.truncation 3⟩, ⟨22584,.truncation 1⟩, ⟨22968,.neighbor⟩, ⟨23768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18683,.neighbor⟩, ⟨19483,.truncation 2⟩, ⟨19491,.fallback⟩, ⟨29653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22584,.truncation 1⟩, ⟨23768,.neighbor⟩, ⟨24568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24568,.neighbor⟩, ⟨25368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17883,19491)]
  | 1, true => [(18683,19491)]
  | 2, true => [(19483,19491)]
  | _, _ => []

end Stage1983

namespace Stage1984

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30453,31249)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7693,.truncation 4⟩, ⟨17871,.truncation 2⟩, ⟨19479,.fallback⟩, ⟨28049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12782,.truncation 3⟩, ⟨22960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16692,.truncation 2⟩, ⟨17871,.neighbor⟩, ⟨18671,.truncation 2⟩, ⟨19479,.fallback⟩, ⟨28849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13582,.truncation 3⟩, ⟨22576,.truncation 1⟩, ⟨22960,.neighbor⟩, ⟨23760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18671,.neighbor⟩, ⟨19471,.truncation 2⟩, ⟨19479,.fallback⟩, ⟨29649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22576,.truncation 1⟩, ⟨23760,.neighbor⟩, ⟨24560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24560,.neighbor⟩, ⟨25360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17871,19479)]
  | 1, true => [(18671,19479)]
  | 2, true => [(19471,19479)]
  | _, _ => []

end Stage1984

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1983.overrides,Stage1983.pieces⟩,Stage1983.quadraticRuns⟩,Stage1983.fullRuns⟩, ⟨⟨⟨Stage1984.overrides,Stage1984.pieces⟩,Stage1984.quadraticRuns⟩,Stage1984.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1984 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5885 (ordinaryHeadBands% 5885,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1982 Rebate800OrdinaryScanReads1981To1982.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1982<headSlot k) (high : headSlot k≤1984) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1983 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1984 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1983=5885 by decide +kernel] at lower
  rw [show firstHeadScore 1984=5889 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5885≤k := lower.trans starts
  have beforeEnd : k<5897 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1982 1984
    Rebate800OrdinaryScanReads1981To1982.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1982To1984

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1984To1985

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1985

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30449,31245)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7673,.truncation 4⟩, ⟨17859,.truncation 2⟩, ⟨19467,.fallback⟩, ⟨28045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12766,.truncation 3⟩, ⟨22952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16680,.truncation 2⟩, ⟨17859,.neighbor⟩, ⟨18659,.truncation 2⟩, ⟨19467,.fallback⟩, ⟨28845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13566,.truncation 3⟩, ⟨22568,.truncation 1⟩, ⟨22952,.neighbor⟩, ⟨23752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18659,.neighbor⟩, ⟨19459,.truncation 2⟩, ⟨19467,.fallback⟩, ⟨29645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22568,.truncation 1⟩, ⟨23752,.neighbor⟩, ⟨24552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24552,.neighbor⟩, ⟨25352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17859,19467)]
  | 1, true => [(18659,19467)]
  | 2, true => [(19459,19467)]
  | _, _ => []

end Stage1985

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1985.overrides,Stage1985.pieces⟩,Stage1985.quadraticRuns⟩,Stage1985.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1985 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5893 (ordinaryHeadBands% 5893,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1984 Rebate800OrdinaryScanReads1982To1984.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1984<headSlot k) (high : headSlot k≤1985) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1985 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1985 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1985=5893 by decide +kernel] at lower
  rw [show firstHeadScore 1985=5893 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5893≤k := lower.trans starts
  have beforeEnd : k<5901 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1984 1985
    Rebate800OrdinaryScanReads1982To1984.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1984To1985

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1985To1986

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1986

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30445,31241)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7653,.truncation 4⟩, ⟨17847,.truncation 2⟩, ⟨19455,.fallback⟩, ⟨28041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12750,.truncation 3⟩, ⟨22944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16668,.truncation 2⟩, ⟨17847,.neighbor⟩, ⟨18647,.truncation 2⟩, ⟨19455,.fallback⟩, ⟨28841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13550,.truncation 3⟩, ⟨22560,.truncation 1⟩, ⟨22944,.neighbor⟩, ⟨23744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18647,.neighbor⟩, ⟨19447,.truncation 2⟩, ⟨19455,.fallback⟩, ⟨29641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22560,.truncation 1⟩, ⟨23744,.neighbor⟩, ⟨24544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24544,.neighbor⟩, ⟨25344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17847,19455)]
  | 1, true => [(18647,19455)]
  | 2, true => [(19447,19455)]
  | _, _ => []

end Stage1986

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1986.overrides,Stage1986.pieces⟩,Stage1986.quadraticRuns⟩,Stage1986.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1986 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5897 (ordinaryHeadBands% 5897,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1985 Rebate800OrdinaryScanReads1984To1985.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1985<headSlot k) (high : headSlot k≤1986) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1986 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1986 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1986=5897 by decide +kernel] at lower
  rw [show firstHeadScore 1986=5897 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5897≤k := lower.trans starts
  have beforeEnd : k<5905 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1985 1986
    Rebate800OrdinaryScanReads1984To1985.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1985To1986

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1986To1987

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1987

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30441,31237)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7633,.truncation 4⟩, ⟨17835,.truncation 2⟩, ⟨19443,.fallback⟩, ⟨28037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12734,.truncation 3⟩, ⟨22936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16655,.truncation 2⟩, ⟨17835,.neighbor⟩, ⟨18635,.truncation 2⟩, ⟨19443,.fallback⟩, ⟨28837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13534,.truncation 3⟩, ⟨22552,.truncation 1⟩, ⟨22936,.neighbor⟩, ⟨23736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18635,.neighbor⟩, ⟨19435,.truncation 2⟩, ⟨19443,.fallback⟩, ⟨29637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22552,.truncation 1⟩, ⟨23736,.neighbor⟩, ⟨24536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24536,.neighbor⟩, ⟨25336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17835,19443)]
  | 1, true => [(18635,19443)]
  | 2, true => [(19435,19443)]
  | _, _ => []

end Stage1987

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1987.overrides,Stage1987.pieces⟩,Stage1987.quadraticRuns⟩,Stage1987.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1987 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5901 (ordinaryHeadBands% 5901,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1986 Rebate800OrdinaryScanReads1985To1986.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1986<headSlot k) (high : headSlot k≤1987) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1987 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1987 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1987=5901 by decide +kernel] at lower
  rw [show firstHeadScore 1987=5901 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5901≤k := lower.trans starts
  have beforeEnd : k<5909 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1986 1987
    Rebate800OrdinaryScanReads1985To1986.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1986To1987

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1987To1988

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1988

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30437,31233)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7613,.truncation 4⟩, ⟨17823,.truncation 2⟩, ⟨19431,.fallback⟩, ⟨28033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12718,.truncation 3⟩, ⟨22928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16643,.truncation 2⟩, ⟨17823,.neighbor⟩, ⟨18623,.truncation 2⟩, ⟨19431,.fallback⟩, ⟨28833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13518,.truncation 3⟩, ⟨22544,.truncation 1⟩, ⟨22928,.neighbor⟩, ⟨23728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18623,.neighbor⟩, ⟨19423,.truncation 2⟩, ⟨19431,.fallback⟩, ⟨29633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22544,.truncation 1⟩, ⟨23728,.neighbor⟩, ⟨24528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24528,.neighbor⟩, ⟨25328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17823,19431)]
  | 1, true => [(18623,19431)]
  | 2, true => [(19423,19431)]
  | _, _ => []

end Stage1988

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1988.overrides,Stage1988.pieces⟩,Stage1988.quadraticRuns⟩,Stage1988.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1988 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5905 (ordinaryHeadBands% 5905,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1987 Rebate800OrdinaryScanReads1986To1987.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1987<headSlot k) (high : headSlot k≤1988) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1988 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1988 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1988=5905 by decide +kernel] at lower
  rw [show firstHeadScore 1988=5905 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5905≤k := lower.trans starts
  have beforeEnd : k<5913 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1987 1988
    Rebate800OrdinaryScanReads1986To1987.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1987To1988

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1988To1990

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1989

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30433,31229)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7593,.truncation 4⟩, ⟨17811,.truncation 2⟩, ⟨19419,.fallback⟩, ⟨28029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12702,.truncation 3⟩, ⟨22920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16631,.truncation 2⟩, ⟨17811,.neighbor⟩, ⟨18611,.truncation 2⟩, ⟨19419,.fallback⟩, ⟨28829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13502,.truncation 3⟩, ⟨22536,.truncation 1⟩, ⟨22920,.neighbor⟩, ⟨23720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18611,.neighbor⟩, ⟨19411,.truncation 2⟩, ⟨19419,.fallback⟩, ⟨29629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22536,.truncation 1⟩, ⟨23720,.neighbor⟩, ⟨24520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24520,.neighbor⟩, ⟨25320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17811,19419)]
  | 1, true => [(18611,19419)]
  | 2, true => [(19411,19419)]
  | _, _ => []

end Stage1989

namespace Stage1990

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30429,31225)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7573,.truncation 4⟩, ⟨17799,.truncation 2⟩, ⟨19407,.fallback⟩, ⟨28025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12686,.truncation 3⟩, ⟨22912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16619,.truncation 2⟩, ⟨17799,.neighbor⟩, ⟨18599,.truncation 2⟩, ⟨19407,.fallback⟩, ⟨28825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13486,.truncation 3⟩, ⟨22528,.truncation 1⟩, ⟨22912,.neighbor⟩, ⟨23712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18599,.neighbor⟩, ⟨19399,.truncation 2⟩, ⟨19407,.fallback⟩, ⟨29625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22528,.truncation 1⟩, ⟨23712,.neighbor⟩, ⟨24512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24512,.neighbor⟩, ⟨25312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17799,19407)]
  | 1, true => [(18599,19407)]
  | 2, true => [(19399,19407)]
  | _, _ => []

end Stage1990

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1989.overrides,Stage1989.pieces⟩,Stage1989.quadraticRuns⟩,Stage1989.fullRuns⟩, ⟨⟨⟨Stage1990.overrides,Stage1990.pieces⟩,Stage1990.quadraticRuns⟩,Stage1990.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1990 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5909 (ordinaryHeadBands% 5909,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1988 Rebate800OrdinaryScanReads1987To1988.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1988<headSlot k) (high : headSlot k≤1990) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1989 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1990 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1989=5909 by decide +kernel] at lower
  rw [show firstHeadScore 1990=5913 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5909≤k := lower.trans starts
  have beforeEnd : k<5921 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1988 1990
    Rebate800OrdinaryScanReads1987To1988.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1988To1990

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1990To1991

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1991

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30425,31221)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7553,.truncation 4⟩, ⟨17787,.truncation 2⟩, ⟨19395,.fallback⟩, ⟨28021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12670,.truncation 3⟩, ⟨22904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16607,.truncation 2⟩, ⟨17787,.neighbor⟩, ⟨18587,.truncation 2⟩, ⟨19395,.fallback⟩, ⟨28821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13470,.truncation 3⟩, ⟨22520,.truncation 1⟩, ⟨22904,.neighbor⟩, ⟨23704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18587,.neighbor⟩, ⟨19387,.truncation 2⟩, ⟨19395,.fallback⟩, ⟨29621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22520,.truncation 1⟩, ⟨23704,.neighbor⟩, ⟨24504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24504,.neighbor⟩, ⟨25304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17787,19395)]
  | 1, true => [(18587,19395)]
  | 2, true => [(19387,19395)]
  | _, _ => []

end Stage1991

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1991.overrides,Stage1991.pieces⟩,Stage1991.quadraticRuns⟩,Stage1991.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1991 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5917 (ordinaryHeadBands% 5917,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1990 Rebate800OrdinaryScanReads1988To1990.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1990<headSlot k) (high : headSlot k≤1991) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1991 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1991 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1991=5917 by decide +kernel] at lower
  rw [show firstHeadScore 1991=5917 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5917≤k := lower.trans starts
  have beforeEnd : k<5925 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1990 1991
    Rebate800OrdinaryScanReads1988To1990.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1990To1991

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1991To1992

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1992

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30421,31217)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7533,.truncation 4⟩, ⟨17775,.truncation 2⟩, ⟨19383,.fallback⟩, ⟨28017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12654,.truncation 3⟩, ⟨22896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16595,.truncation 2⟩, ⟨17775,.neighbor⟩, ⟨18575,.truncation 2⟩, ⟨19383,.fallback⟩, ⟨28817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13454,.truncation 3⟩, ⟨22512,.truncation 1⟩, ⟨22896,.neighbor⟩, ⟨23696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18575,.neighbor⟩, ⟨19375,.truncation 2⟩, ⟨19383,.fallback⟩, ⟨29617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22512,.truncation 1⟩, ⟨23696,.neighbor⟩, ⟨24496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24496,.neighbor⟩, ⟨25296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17775,19383)]
  | 1, true => [(18575,19383)]
  | 2, true => [(19375,19383)]
  | _, _ => []

end Stage1992

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1992.overrides,Stage1992.pieces⟩,Stage1992.quadraticRuns⟩,Stage1992.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1992.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5921 (ordinaryHeadBands% 5921,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1991 Rebate800OrdinaryScanReads1990To1991.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1991<headSlot k) (high : headSlot k≤1992) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1992 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1992 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1992=5921 by decide +kernel] at lower
  rw [show firstHeadScore 1992=5921 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5921≤k := lower.trans starts
  have beforeEnd : k<5929 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1991 1992
    Rebate800OrdinaryScanReads1990To1991.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1991To1992

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1960To1992

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1960 1992 Rebate800OrdinaryBoundary1960.packed Rebate800OrdinaryBoundary1992.packed :=
  ((((((((((((((((((((((((Rebate800OrdinaryScanReads1960To1962.block).append Rebate800OrdinaryScanReads1962To1963.block).append Rebate800OrdinaryScanReads1963To1964.block).append Rebate800OrdinaryScanReads1964To1965.block).append Rebate800OrdinaryScanReads1965To1966.block).append Rebate800OrdinaryScanReads1966To1968.block).append Rebate800OrdinaryScanReads1968To1969.block).append Rebate800OrdinaryScanReads1969To1970.block).append Rebate800OrdinaryScanReads1970To1972.block).append Rebate800OrdinaryScanReads1972To1973.block).append Rebate800OrdinaryScanReads1973To1974.block).append Rebate800OrdinaryScanReads1974To1976.block).append Rebate800OrdinaryScanReads1976To1978.block).append Rebate800OrdinaryScanReads1978To1979.block).append Rebate800OrdinaryScanReads1979To1980.block).append Rebate800OrdinaryScanReads1980To1981.block).append Rebate800OrdinaryScanReads1981To1982.block).append Rebate800OrdinaryScanReads1982To1984.block).append Rebate800OrdinaryScanReads1984To1985.block).append Rebate800OrdinaryScanReads1985To1986.block).append Rebate800OrdinaryScanReads1986To1987.block).append Rebate800OrdinaryScanReads1987To1988.block).append Rebate800OrdinaryScanReads1988To1990.block).append Rebate800OrdinaryScanReads1990To1991.block).append Rebate800OrdinaryScanReads1991To1992.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1960To1992
