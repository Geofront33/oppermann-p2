import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2168
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2200

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2168To2170

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2169

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14967,.truncation 2⟩, ⟨15783,.fallback⟩, ⟨27081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8910,.truncation 3⟩, ⟨21024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13788,.truncation 2⟩, ⟨14967,.neighbor⟩, ⟨15767,.truncation 2⟩, ⟨15783,.fallback⟩, ⟨27881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20637,.truncation 1⟩, ⟨21024,.neighbor⟩, ⟨21824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20637,.truncation 1⟩, ⟨21824,.neighbor⟩, ⟨22624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14967,15783)]
  | 1, true => [(15767,15783)]
  | _, _ => []

end Stage2169

namespace Stage2170

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14943,.truncation 2⟩, ⟨15759,.fallback⟩, ⟨27073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8878,.truncation 3⟩, ⟨21008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13764,.truncation 2⟩, ⟨14943,.neighbor⟩, ⟨15743,.truncation 2⟩, ⟨15759,.fallback⟩, ⟨27873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20621,.truncation 1⟩, ⟨21008,.neighbor⟩, ⟨21808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20621,.truncation 1⟩, ⟨21808,.neighbor⟩, ⟨22608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14943,15759)]
  | 1, true => [(15743,15759)]
  | _, _ => []

end Stage2170

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2169.overrides,Stage2169.pieces⟩,Stage2169.quadraticRuns⟩,Stage2169.fullRuns⟩, ⟨⟨⟨Stage2170.overrides,Stage2170.pieces⟩,Stage2170.quadraticRuns⟩,Stage2170.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2170 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6857 (ordinaryHeadBands% 6857,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2168 Rebate800OrdinaryBoundary2168.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2168<headSlot k) (high : headSlot k≤2170) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2169 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2170 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2169=6857 by decide +kernel] at lower
  rw [show firstHeadScore 2170=6865 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6857≤k := lower.trans starts
  have beforeEnd : k<6873 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2168 2170
    Rebate800OrdinaryBoundary2168.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2168To2170

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2170To2172

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2171

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14919,.truncation 2⟩, ⟨15735,.fallback⟩, ⟨27065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8846,.truncation 3⟩, ⟨20992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14919,.neighbor⟩, ⟨15719,.truncation 2⟩, ⟨15735,.fallback⟩, ⟨27865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20605,.truncation 1⟩, ⟨20992,.neighbor⟩, ⟨21792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21792,.neighbor⟩, ⟨22592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14919,15735)]
  | 1, true => [(15719,15735)]
  | _, _ => []

end Stage2171

namespace Stage2172

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14895,.truncation 2⟩, ⟨15711,.fallback⟩, ⟨27057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8814,.truncation 3⟩, ⟨20976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14895,.neighbor⟩, ⟨15695,.truncation 2⟩, ⟨15711,.fallback⟩, ⟨27857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20589,.truncation 1⟩, ⟨20976,.neighbor⟩, ⟨21776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21776,.neighbor⟩, ⟨22576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14895,15711)]
  | 1, true => [(15695,15711)]
  | _, _ => []

end Stage2172

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2171.overrides,Stage2171.pieces⟩,Stage2171.quadraticRuns⟩,Stage2171.fullRuns⟩, ⟨⟨⟨Stage2172.overrides,Stage2172.pieces⟩,Stage2172.quadraticRuns⟩,Stage2172.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2172 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6873 (ordinaryHeadBands% 6873,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2170 Rebate800OrdinaryScanReads2168To2170.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2170<headSlot k) (high : headSlot k≤2172) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2171 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2172 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2171=6873 by decide +kernel] at lower
  rw [show firstHeadScore 2172=6881 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6873≤k := lower.trans starts
  have beforeEnd : k<6889 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2170 2172
    Rebate800OrdinaryScanReads2168To2170.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2170To2172

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2172To2174

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2173

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14871,.truncation 2⟩, ⟨15687,.fallback⟩, ⟨27049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8782,.truncation 3⟩, ⟨20960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14871,.neighbor⟩, ⟨15671,.truncation 2⟩, ⟨15687,.fallback⟩, ⟨27849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20573,.truncation 1⟩, ⟨20960,.neighbor⟩, ⟨21760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21760,.neighbor⟩, ⟨22560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14871,15687)]
  | 1, true => [(15671,15687)]
  | _, _ => []

end Stage2173

namespace Stage2174

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14847,.truncation 2⟩, ⟨15663,.fallback⟩, ⟨27041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8750,.truncation 3⟩, ⟨20944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14847,.neighbor⟩, ⟨15647,.truncation 2⟩, ⟨15663,.fallback⟩, ⟨27841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20557,.truncation 1⟩, ⟨20944,.neighbor⟩, ⟨21744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21744,.neighbor⟩, ⟨22544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14847,15663)]
  | 1, true => [(15647,15663)]
  | _, _ => []

end Stage2174

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2173.overrides,Stage2173.pieces⟩,Stage2173.quadraticRuns⟩,Stage2173.fullRuns⟩, ⟨⟨⟨Stage2174.overrides,Stage2174.pieces⟩,Stage2174.quadraticRuns⟩,Stage2174.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2174 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6889 (ordinaryHeadBands% 6889,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2172 Rebate800OrdinaryScanReads2170To2172.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2172<headSlot k) (high : headSlot k≤2174) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2173 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2174 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2173=6889 by decide +kernel] at lower
  rw [show firstHeadScore 2174=6897 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6889≤k := lower.trans starts
  have beforeEnd : k<6905 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2172 2174
    Rebate800OrdinaryScanReads2170To2172.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2172To2174

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2174To2176

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2175

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14823,.truncation 2⟩, ⟨15639,.fallback⟩, ⟨27033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8718,.truncation 3⟩, ⟨20928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14823,.neighbor⟩, ⟨15623,.truncation 2⟩, ⟨15639,.fallback⟩, ⟨27833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20541,.truncation 1⟩, ⟨20928,.neighbor⟩, ⟨21728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21728,.neighbor⟩, ⟨22528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14823,15639)]
  | 1, true => [(15623,15639)]
  | _, _ => []

end Stage2175

namespace Stage2176

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14799,.truncation 2⟩, ⟨15615,.fallback⟩, ⟨27025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8686,.truncation 3⟩, ⟨20912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14799,.neighbor⟩, ⟨15599,.truncation 2⟩, ⟨15615,.fallback⟩, ⟨27825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20525,.truncation 1⟩, ⟨20912,.neighbor⟩, ⟨21712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21712,.neighbor⟩, ⟨22512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14799,15615)]
  | 1, true => [(15599,15615)]
  | _, _ => []

end Stage2176

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2175.overrides,Stage2175.pieces⟩,Stage2175.quadraticRuns⟩,Stage2175.fullRuns⟩, ⟨⟨⟨Stage2176.overrides,Stage2176.pieces⟩,Stage2176.quadraticRuns⟩,Stage2176.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2176 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6905 (ordinaryHeadBands% 6905,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2174 Rebate800OrdinaryScanReads2172To2174.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2174<headSlot k) (high : headSlot k≤2176) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2175 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2176 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2175=6905 by decide +kernel] at lower
  rw [show firstHeadScore 2176=6913 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6905≤k := lower.trans starts
  have beforeEnd : k<6921 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2174 2176
    Rebate800OrdinaryScanReads2172To2174.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2174To2176

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2176To2178

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2177

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14775,.truncation 2⟩, ⟨15591,.fallback⟩, ⟨27017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8654,.truncation 3⟩, ⟨20896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14775,.neighbor⟩, ⟨15575,.truncation 2⟩, ⟨15591,.fallback⟩, ⟨27817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20509,.truncation 1⟩, ⟨20896,.neighbor⟩, ⟨21696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21696,.neighbor⟩, ⟨22496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14775,15591)]
  | 1, true => [(15575,15591)]
  | _, _ => []

end Stage2177

namespace Stage2178

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14751,.truncation 2⟩, ⟨15567,.fallback⟩, ⟨27009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8622,.truncation 3⟩, ⟨20880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14751,.neighbor⟩, ⟨15551,.truncation 2⟩, ⟨15567,.fallback⟩, ⟨27809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20493,.truncation 1⟩, ⟨20880,.neighbor⟩, ⟨21680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21680,.neighbor⟩, ⟨22480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14751,15567)]
  | 1, true => [(15551,15567)]
  | _, _ => []

end Stage2178

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2177.overrides,Stage2177.pieces⟩,Stage2177.quadraticRuns⟩,Stage2177.fullRuns⟩, ⟨⟨⟨Stage2178.overrides,Stage2178.pieces⟩,Stage2178.quadraticRuns⟩,Stage2178.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2178 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6921 (ordinaryHeadBands% 6921,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2176 Rebate800OrdinaryScanReads2174To2176.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2176<headSlot k) (high : headSlot k≤2178) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2177 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2178 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2177=6921 by decide +kernel] at lower
  rw [show firstHeadScore 2178=6929 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6921≤k := lower.trans starts
  have beforeEnd : k<6937 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2176 2178
    Rebate800OrdinaryScanReads2174To2176.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2176To2178

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2178To2180

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2179

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14727,.truncation 2⟩, ⟨15543,.fallback⟩, ⟨27001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8590,.truncation 3⟩, ⟨20864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14727,.neighbor⟩, ⟨15527,.truncation 2⟩, ⟨15543,.fallback⟩, ⟨27801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20477,.truncation 1⟩, ⟨20864,.neighbor⟩, ⟨21664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21664,.neighbor⟩, ⟨22464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14727,15543)]
  | 1, true => [(15527,15543)]
  | _, _ => []

end Stage2179

namespace Stage2180

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14703,.truncation 2⟩, ⟨15519,.fallback⟩, ⟨26993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8558,.truncation 3⟩, ⟨20848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14703,.neighbor⟩, ⟨15503,.truncation 2⟩, ⟨15519,.fallback⟩, ⟨27793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20461,.truncation 1⟩, ⟨20848,.neighbor⟩, ⟨21648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21648,.neighbor⟩, ⟨22448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14703,15519)]
  | 1, true => [(15503,15519)]
  | _, _ => []

end Stage2180

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2179.overrides,Stage2179.pieces⟩,Stage2179.quadraticRuns⟩,Stage2179.fullRuns⟩, ⟨⟨⟨Stage2180.overrides,Stage2180.pieces⟩,Stage2180.quadraticRuns⟩,Stage2180.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2180 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6937 (ordinaryHeadBands% 6937,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2178 Rebate800OrdinaryScanReads2176To2178.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2178<headSlot k) (high : headSlot k≤2180) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2179 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2180 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2179=6937 by decide +kernel] at lower
  rw [show firstHeadScore 2180=6945 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6937≤k := lower.trans starts
  have beforeEnd : k<6953 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2178 2180
    Rebate800OrdinaryScanReads2176To2178.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2178To2180

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2180To2182

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2181

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14679,.truncation 2⟩, ⟨15495,.fallback⟩, ⟨26985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8526,.truncation 3⟩, ⟨20832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14679,.neighbor⟩, ⟨15479,.truncation 2⟩, ⟨15495,.fallback⟩, ⟨27785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20445,.truncation 1⟩, ⟨20832,.neighbor⟩, ⟨21632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21632,.neighbor⟩, ⟨22432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14679,15495)]
  | 1, true => [(15479,15495)]
  | _, _ => []

end Stage2181

namespace Stage2182

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14655,.truncation 2⟩, ⟨15471,.fallback⟩, ⟨26977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8494,.truncation 3⟩, ⟨20816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14655,.neighbor⟩, ⟨15455,.truncation 2⟩, ⟨15471,.fallback⟩, ⟨27777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20429,.truncation 1⟩, ⟨20816,.neighbor⟩, ⟨21616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21616,.neighbor⟩, ⟨22416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14655,15471)]
  | 1, true => [(15455,15471)]
  | _, _ => []

end Stage2182

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2181.overrides,Stage2181.pieces⟩,Stage2181.quadraticRuns⟩,Stage2181.fullRuns⟩, ⟨⟨⟨Stage2182.overrides,Stage2182.pieces⟩,Stage2182.quadraticRuns⟩,Stage2182.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2182 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6953 (ordinaryHeadBands% 6953,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2180 Rebate800OrdinaryScanReads2178To2180.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2180<headSlot k) (high : headSlot k≤2182) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2181 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2182 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2181=6953 by decide +kernel] at lower
  rw [show firstHeadScore 2182=6961 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6953≤k := lower.trans starts
  have beforeEnd : k<6969 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2180 2182
    Rebate800OrdinaryScanReads2178To2180.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2180To2182

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2182To2184

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2183

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14631,.truncation 2⟩, ⟨15447,.fallback⟩, ⟨26969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8462,.truncation 3⟩, ⟨20800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14631,.neighbor⟩, ⟨15431,.truncation 2⟩, ⟨15447,.fallback⟩, ⟨27769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20413,.truncation 1⟩, ⟨20800,.neighbor⟩, ⟨21600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21600,.neighbor⟩, ⟨22400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14631,15447)]
  | 1, true => [(15431,15447)]
  | _, _ => []

end Stage2183

namespace Stage2184

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14607,.truncation 2⟩, ⟨15423,.fallback⟩, ⟨26961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8430,.truncation 3⟩, ⟨20784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14607,.neighbor⟩, ⟨15407,.truncation 2⟩, ⟨15423,.fallback⟩, ⟨27761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20397,.truncation 1⟩, ⟨20784,.neighbor⟩, ⟨21584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21584,.neighbor⟩, ⟨22384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14607,15423)]
  | 1, true => [(15407,15423)]
  | _, _ => []

end Stage2184

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2183.overrides,Stage2183.pieces⟩,Stage2183.quadraticRuns⟩,Stage2183.fullRuns⟩, ⟨⟨⟨Stage2184.overrides,Stage2184.pieces⟩,Stage2184.quadraticRuns⟩,Stage2184.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2184 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6969 (ordinaryHeadBands% 6969,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2182 Rebate800OrdinaryScanReads2180To2182.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2182<headSlot k) (high : headSlot k≤2184) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2183 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2184 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2183=6969 by decide +kernel] at lower
  rw [show firstHeadScore 2184=6977 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6969≤k := lower.trans starts
  have beforeEnd : k<6985 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2182 2184
    Rebate800OrdinaryScanReads2180To2182.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2182To2184

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2184To2186

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2185

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14583,.truncation 2⟩, ⟨15399,.fallback⟩, ⟨26953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8398,.truncation 3⟩, ⟨20768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14583,.neighbor⟩, ⟨15383,.truncation 2⟩, ⟨15399,.fallback⟩, ⟨27753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20381,.truncation 1⟩, ⟨20768,.neighbor⟩, ⟨21568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21568,.neighbor⟩, ⟨22368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14583,15399)]
  | 1, true => [(15383,15399)]
  | _, _ => []

end Stage2185

namespace Stage2186

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14559,.truncation 2⟩, ⟨15375,.fallback⟩, ⟨26945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8366,.truncation 3⟩, ⟨20752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14559,.neighbor⟩, ⟨15359,.truncation 2⟩, ⟨15375,.fallback⟩, ⟨27745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20365,.truncation 1⟩, ⟨20752,.neighbor⟩, ⟨21552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21552,.neighbor⟩, ⟨22352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14559,15375)]
  | 1, true => [(15359,15375)]
  | _, _ => []

end Stage2186

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2185.overrides,Stage2185.pieces⟩,Stage2185.quadraticRuns⟩,Stage2185.fullRuns⟩, ⟨⟨⟨Stage2186.overrides,Stage2186.pieces⟩,Stage2186.quadraticRuns⟩,Stage2186.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2186 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6985 (ordinaryHeadBands% 6985,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2184 Rebate800OrdinaryScanReads2182To2184.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2184<headSlot k) (high : headSlot k≤2186) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2185 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2186 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2185=6985 by decide +kernel] at lower
  rw [show firstHeadScore 2186=6993 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6985≤k := lower.trans starts
  have beforeEnd : k<7001 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2184 2186
    Rebate800OrdinaryScanReads2182To2184.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2184To2186

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2186To2188

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2187

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14535,.truncation 2⟩, ⟨15351,.fallback⟩, ⟨26937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8334,.truncation 3⟩, ⟨20736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14535,.neighbor⟩, ⟨15335,.truncation 2⟩, ⟨15351,.fallback⟩, ⟨27737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20349,.truncation 1⟩, ⟨20736,.neighbor⟩, ⟨21536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21536,.neighbor⟩, ⟨22336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14535,15351)]
  | 1, true => [(15335,15351)]
  | _, _ => []

end Stage2187

namespace Stage2188

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14511,.truncation 2⟩, ⟨15327,.fallback⟩, ⟨26929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8302,.truncation 3⟩, ⟨20720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14511,.neighbor⟩, ⟨15311,.truncation 2⟩, ⟨15327,.fallback⟩, ⟨27729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20333,.truncation 1⟩, ⟨20720,.neighbor⟩, ⟨21520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21520,.neighbor⟩, ⟨22320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14511,15327)]
  | 1, true => [(15311,15327)]
  | _, _ => []

end Stage2188

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2187.overrides,Stage2187.pieces⟩,Stage2187.quadraticRuns⟩,Stage2187.fullRuns⟩, ⟨⟨⟨Stage2188.overrides,Stage2188.pieces⟩,Stage2188.quadraticRuns⟩,Stage2188.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2188 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7001 (ordinaryHeadBands% 7001,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2186 Rebate800OrdinaryScanReads2184To2186.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2186<headSlot k) (high : headSlot k≤2188) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2187 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2188 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2187=7001 by decide +kernel] at lower
  rw [show firstHeadScore 2188=7009 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7001≤k := lower.trans starts
  have beforeEnd : k<7017 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2186 2188
    Rebate800OrdinaryScanReads2184To2186.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2186To2188

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2188To2190

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2189

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14487,.truncation 2⟩, ⟨15303,.fallback⟩, ⟨26921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8270,.truncation 3⟩, ⟨20704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14487,.neighbor⟩, ⟨15287,.truncation 2⟩, ⟨15303,.fallback⟩, ⟨27721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20317,.truncation 1⟩, ⟨20704,.neighbor⟩, ⟨21504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21504,.neighbor⟩, ⟨22304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14487,15303)]
  | 1, true => [(15287,15303)]
  | _, _ => []

end Stage2189

namespace Stage2190

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14463,.truncation 2⟩, ⟨15279,.fallback⟩, ⟨26913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8238,.truncation 3⟩, ⟨20688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14463,.neighbor⟩, ⟨15263,.truncation 2⟩, ⟨15279,.fallback⟩, ⟨27713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20301,.truncation 1⟩, ⟨20688,.neighbor⟩, ⟨21488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21488,.neighbor⟩, ⟨22288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14463,15279)]
  | 1, true => [(15263,15279)]
  | _, _ => []

end Stage2190

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2189.overrides,Stage2189.pieces⟩,Stage2189.quadraticRuns⟩,Stage2189.fullRuns⟩, ⟨⟨⟨Stage2190.overrides,Stage2190.pieces⟩,Stage2190.quadraticRuns⟩,Stage2190.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2190 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7017 (ordinaryHeadBands% 7017,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2188 Rebate800OrdinaryScanReads2186To2188.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2188<headSlot k) (high : headSlot k≤2190) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2189 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2190 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2189=7017 by decide +kernel] at lower
  rw [show firstHeadScore 2190=7025 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7017≤k := lower.trans starts
  have beforeEnd : k<7033 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2188 2190
    Rebate800OrdinaryScanReads2186To2188.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2188To2190

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2190To2192

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2191

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14439,.truncation 2⟩, ⟨15255,.fallback⟩, ⟨26905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8206,.truncation 3⟩, ⟨20672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14439,.neighbor⟩, ⟨15239,.truncation 2⟩, ⟨15255,.fallback⟩, ⟨27705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20285,.truncation 1⟩, ⟨20672,.neighbor⟩, ⟨21472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21472,.neighbor⟩, ⟨22272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14439,15255)]
  | 1, true => [(15239,15255)]
  | _, _ => []

end Stage2191

namespace Stage2192

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14415,.truncation 2⟩, ⟨15231,.fallback⟩, ⟨26897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8174,.truncation 3⟩, ⟨20656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14415,.neighbor⟩, ⟨15215,.truncation 2⟩, ⟨15231,.fallback⟩, ⟨27697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20269,.truncation 1⟩, ⟨20656,.neighbor⟩, ⟨21456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21456,.neighbor⟩, ⟨22256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14415,15231)]
  | 1, true => [(15215,15231)]
  | _, _ => []

end Stage2192

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2191.overrides,Stage2191.pieces⟩,Stage2191.quadraticRuns⟩,Stage2191.fullRuns⟩, ⟨⟨⟨Stage2192.overrides,Stage2192.pieces⟩,Stage2192.quadraticRuns⟩,Stage2192.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2192 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7033 (ordinaryHeadBands% 7033,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2190 Rebate800OrdinaryScanReads2188To2190.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2190<headSlot k) (high : headSlot k≤2192) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2191 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2192 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2191=7033 by decide +kernel] at lower
  rw [show firstHeadScore 2192=7041 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7033≤k := lower.trans starts
  have beforeEnd : k<7049 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2190 2192
    Rebate800OrdinaryScanReads2188To2190.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2190To2192

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2192To2194

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2193

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14391,.truncation 2⟩, ⟨15207,.fallback⟩, ⟨26889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8142,.truncation 3⟩, ⟨20640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14391,.neighbor⟩, ⟨15191,.truncation 2⟩, ⟨15207,.fallback⟩, ⟨27689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20253,.truncation 1⟩, ⟨20640,.neighbor⟩, ⟨21440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21440,.neighbor⟩, ⟨22240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14391,15207)]
  | 1, true => [(15191,15207)]
  | _, _ => []

end Stage2193

namespace Stage2194

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14367,.truncation 2⟩, ⟨15183,.fallback⟩, ⟨26881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8110,.truncation 3⟩, ⟨20624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14367,.neighbor⟩, ⟨15167,.truncation 2⟩, ⟨15183,.fallback⟩, ⟨27681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20237,.truncation 1⟩, ⟨20624,.neighbor⟩, ⟨21424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21424,.neighbor⟩, ⟨22224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14367,15183)]
  | 1, true => [(15167,15183)]
  | _, _ => []

end Stage2194

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2193.overrides,Stage2193.pieces⟩,Stage2193.quadraticRuns⟩,Stage2193.fullRuns⟩, ⟨⟨⟨Stage2194.overrides,Stage2194.pieces⟩,Stage2194.quadraticRuns⟩,Stage2194.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2194 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7049 (ordinaryHeadBands% 7049,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2192 Rebate800OrdinaryScanReads2190To2192.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2192<headSlot k) (high : headSlot k≤2194) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2193 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2194 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2193=7049 by decide +kernel] at lower
  rw [show firstHeadScore 2194=7057 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7049≤k := lower.trans starts
  have beforeEnd : k<7065 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2192 2194
    Rebate800OrdinaryScanReads2190To2192.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2192To2194

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2194To2196

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2195

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14343,.truncation 2⟩, ⟨15159,.fallback⟩, ⟨26873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8078,.truncation 3⟩, ⟨20608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14343,.neighbor⟩, ⟨15143,.truncation 2⟩, ⟨15159,.fallback⟩, ⟨27673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20221,.truncation 1⟩, ⟨20608,.neighbor⟩, ⟨21408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21408,.neighbor⟩, ⟨22208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14343,15159)]
  | 1, true => [(15143,15159)]
  | _, _ => []

end Stage2195

namespace Stage2196

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14319,.truncation 2⟩, ⟨15135,.fallback⟩, ⟨26865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8046,.truncation 3⟩, ⟨20592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14319,.neighbor⟩, ⟨15119,.truncation 2⟩, ⟨15135,.fallback⟩, ⟨27665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20205,.truncation 1⟩, ⟨20592,.neighbor⟩, ⟨21392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21392,.neighbor⟩, ⟨22192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14319,15135)]
  | 1, true => [(15119,15135)]
  | _, _ => []

end Stage2196

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2195.overrides,Stage2195.pieces⟩,Stage2195.quadraticRuns⟩,Stage2195.fullRuns⟩, ⟨⟨⟨Stage2196.overrides,Stage2196.pieces⟩,Stage2196.quadraticRuns⟩,Stage2196.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2196 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7065 (ordinaryHeadBands% 7065,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2194 Rebate800OrdinaryScanReads2192To2194.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2194<headSlot k) (high : headSlot k≤2196) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2195 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2196 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2195=7065 by decide +kernel] at lower
  rw [show firstHeadScore 2196=7073 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7065≤k := lower.trans starts
  have beforeEnd : k<7081 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2194 2196
    Rebate800OrdinaryScanReads2192To2194.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2194To2196

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2196To2198

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2197

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14295,.truncation 2⟩, ⟨15111,.fallback⟩, ⟨26857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨8014,.truncation 3⟩, ⟨20576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14295,.neighbor⟩, ⟨15095,.truncation 2⟩, ⟨15111,.fallback⟩, ⟨27657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20189,.truncation 1⟩, ⟨20576,.neighbor⟩, ⟨21376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21376,.neighbor⟩, ⟨22176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14295,15111)]
  | 1, true => [(15095,15111)]
  | _, _ => []

end Stage2197

namespace Stage2198

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14271,.truncation 2⟩, ⟨15087,.fallback⟩, ⟨26849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7982,.truncation 3⟩, ⟨20560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14271,.neighbor⟩, ⟨15071,.truncation 2⟩, ⟨15087,.fallback⟩, ⟨27649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20173,.truncation 1⟩, ⟨20560,.neighbor⟩, ⟨21360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21360,.neighbor⟩, ⟨22160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14271,15087)]
  | 1, true => [(15071,15087)]
  | _, _ => []

end Stage2198

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2197.overrides,Stage2197.pieces⟩,Stage2197.quadraticRuns⟩,Stage2197.fullRuns⟩, ⟨⟨⟨Stage2198.overrides,Stage2198.pieces⟩,Stage2198.quadraticRuns⟩,Stage2198.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2198 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7081 (ordinaryHeadBands% 7081,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2196 Rebate800OrdinaryScanReads2194To2196.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2196<headSlot k) (high : headSlot k≤2198) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2197 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2198 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2197=7081 by decide +kernel] at lower
  rw [show firstHeadScore 2198=7089 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7081≤k := lower.trans starts
  have beforeEnd : k<7097 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2196 2198
    Rebate800OrdinaryScanReads2194To2196.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2196To2198

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2198To2200

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2199

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14247,.truncation 2⟩, ⟨15063,.fallback⟩, ⟨26841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7950,.truncation 3⟩, ⟨20544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14247,.neighbor⟩, ⟨15047,.truncation 2⟩, ⟨15063,.fallback⟩, ⟨27641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20157,.truncation 1⟩, ⟨20544,.neighbor⟩, ⟨21344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21344,.neighbor⟩, ⟨22144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14247,15063)]
  | 1, true => [(15047,15063)]
  | _, _ => []

end Stage2199

namespace Stage2200

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14223,.truncation 2⟩, ⟨15039,.fallback⟩, ⟨26833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7918,.truncation 3⟩, ⟨20528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14223,.neighbor⟩, ⟨15023,.truncation 2⟩, ⟨15039,.fallback⟩, ⟨27633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20140,.truncation 1⟩, ⟨20528,.neighbor⟩, ⟨21328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21328,.neighbor⟩, ⟨22128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14223,15039)]
  | 1, true => [(15023,15039)]
  | _, _ => []

end Stage2200

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2199.overrides,Stage2199.pieces⟩,Stage2199.quadraticRuns⟩,Stage2199.fullRuns⟩, ⟨⟨⟨Stage2200.overrides,Stage2200.pieces⟩,Stage2200.quadraticRuns⟩,Stage2200.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2200.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7097 (ordinaryHeadBands% 7097,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2198 Rebate800OrdinaryScanReads2196To2198.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2198<headSlot k) (high : headSlot k≤2200) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2199 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2200 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2199=7097 by decide +kernel] at lower
  rw [show firstHeadScore 2200=7105 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7097≤k := lower.trans starts
  have beforeEnd : k<7113 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2198 2200
    Rebate800OrdinaryScanReads2196To2198.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2198To2200

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2168To2200

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2168 2200 Rebate800OrdinaryBoundary2168.packed Rebate800OrdinaryBoundary2200.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads2168To2170.block).append Rebate800OrdinaryScanReads2170To2172.block).append Rebate800OrdinaryScanReads2172To2174.block).append Rebate800OrdinaryScanReads2174To2176.block).append Rebate800OrdinaryScanReads2176To2178.block).append Rebate800OrdinaryScanReads2178To2180.block).append Rebate800OrdinaryScanReads2180To2182.block).append Rebate800OrdinaryScanReads2182To2184.block).append Rebate800OrdinaryScanReads2184To2186.block).append Rebate800OrdinaryScanReads2186To2188.block).append Rebate800OrdinaryScanReads2188To2190.block).append Rebate800OrdinaryScanReads2190To2192.block).append Rebate800OrdinaryScanReads2192To2194.block).append Rebate800OrdinaryScanReads2194To2196.block).append Rebate800OrdinaryScanReads2196To2198.block).append Rebate800OrdinaryScanReads2198To2200.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2168To2200
