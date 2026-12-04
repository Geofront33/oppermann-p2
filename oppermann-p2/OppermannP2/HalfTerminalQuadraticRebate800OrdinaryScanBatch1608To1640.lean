import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1608
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1640

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1608To1610

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1609

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14303,.truncation 4⟩, ⟨22371,.truncation 2⟩, ⟨23083,.fallback⟩, ⟨29549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18695,.truncation 3⟩, ⟨25960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14301,.truncation 4⟩, ⟨21191,.truncation 2⟩, ⟨22371,.neighbor⟩, ⟨23083,.truncation 2⟩, ⟨30349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17445,.truncation 3⟩, ⟨17448,.neighbor⟩, ⟨17449,.truncation 3⟩, ⟨18695,.neighbor⟩, ⟨25576,.truncation 1⟩, ⟨25960,.neighbor⟩, ⟨26760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14300,.truncation 4⟩, ⟨21191,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17413,.truncation 3⟩, ⟨17414,.neighbor⟩, ⟨17415,.truncation 3⟩, ⟨18695,.neighbor⟩, ⟨25576,.truncation 1⟩, ⟨26760,.neighbor⟩, ⟨27471,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21191,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18695,.neighbor⟩, ⟨25576,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22371,23083)]
  | _, _ => []

end Stage1609

namespace Stage1610

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14285,.truncation 4⟩, ⟨22359,.truncation 2⟩, ⟨23074,.fallback⟩, ⟨29545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18683,.truncation 3⟩, ⟨25952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14285,.truncation 4⟩, ⟨21179,.truncation 2⟩, ⟨22359,.neighbor⟩, ⟨23075,.truncation 2⟩, ⟨30345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17432,.truncation 3⟩, ⟨17434,.neighbor⟩, ⟨17435,.truncation 3⟩, ⟨17437,.neighbor⟩, ⟨17438,.truncation 3⟩, ⟨17440,.neighbor⟩, ⟨17441,.truncation 3⟩, ⟨18683,.neighbor⟩, ⟨25568,.truncation 1⟩, ⟨25952,.neighbor⟩, ⟨26752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14284,.truncation 4⟩, ⟨21179,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17397,.truncation 3⟩, ⟨17399,.neighbor⟩, ⟨17401,.truncation 3⟩, ⟨17402,.neighbor⟩, ⟨17403,.truncation 3⟩, ⟨17404,.neighbor⟩, ⟨17407,.truncation 3⟩, ⟨17409,.neighbor⟩, ⟨17410,.truncation 3⟩, ⟨18683,.neighbor⟩, ⟨25568,.truncation 1⟩, ⟨26752,.neighbor⟩, ⟨27464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21179,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18683,.neighbor⟩, ⟨25568,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22359,23074)]
  | _, _ => []

end Stage1610

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1609.overrides,Stage1609.pieces⟩,Stage1609.quadraticRuns⟩,Stage1609.fullRuns⟩, ⟨⟨⟨Stage1610.overrides,Stage1610.pieces⟩,Stage1610.quadraticRuns⟩,Stage1610.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1610 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4389 (ordinaryHeadBands% 4389,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1608 Rebate800OrdinaryBoundary1608.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1608<headSlot k) (high : headSlot k≤1610) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1609 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1610 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1609=4389 by decide +kernel] at lower
  rw [show firstHeadScore 1610=4393 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4389≤k := lower.trans starts
  have beforeEnd : k<4401 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1608 1610
    Rebate800OrdinaryBoundary1608.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1608To1610

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1610To1612

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1611

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14267,.truncation 4⟩, ⟨22347,.truncation 2⟩, ⟨23066,.fallback⟩, ⟨29541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18670,.truncation 3⟩, ⟨25944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14266,.truncation 4⟩, ⟨21167,.truncation 2⟩, ⟨22347,.neighbor⟩, ⟨23067,.truncation 2⟩, ⟨30341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17419,.truncation 3⟩, ⟨17420,.neighbor⟩, ⟨17422,.truncation 3⟩, ⟨17425,.neighbor⟩, ⟨17426,.truncation 3⟩, ⟨18670,.neighbor⟩, ⟨25560,.truncation 1⟩, ⟨25944,.neighbor⟩, ⟨26744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14265,.truncation 4⟩, ⟨21167,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17383,.truncation 3⟩, ⟨17384,.neighbor⟩, ⟨17389,.truncation 3⟩, ⟨17391,.neighbor⟩, ⟨17394,.truncation 3⟩, ⟨18670,.neighbor⟩, ⟨25560,.truncation 1⟩, ⟨26744,.neighbor⟩, ⟨27460,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21167,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18670,.neighbor⟩, ⟨25560,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22347,23066)]
  | _, _ => []

end Stage1611

namespace Stage1612

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14251,.truncation 4⟩, ⟨22335,.truncation 2⟩, ⟨23055,.fallback⟩, ⟨29537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18656,.truncation 3⟩, ⟨25936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14250,.truncation 4⟩, ⟨21155,.truncation 2⟩, ⟨22335,.neighbor⟩, ⟨23055,.truncation 2⟩, ⟨30337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17411,.truncation 3⟩, ⟨18656,.neighbor⟩, ⟨25552,.truncation 1⟩, ⟨25936,.neighbor⟩, ⟨26736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14248,.truncation 4⟩, ⟨21155,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17379,.truncation 3⟩, ⟨18656,.neighbor⟩, ⟨25552,.truncation 1⟩, ⟨26736,.neighbor⟩, ⟨27456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21155,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18656,.neighbor⟩, ⟨25552,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22335,23055)]
  | _, _ => []

end Stage1612

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1611.overrides,Stage1611.pieces⟩,Stage1611.quadraticRuns⟩,Stage1611.fullRuns⟩, ⟨⟨⟨Stage1612.overrides,Stage1612.pieces⟩,Stage1612.quadraticRuns⟩,Stage1612.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1612 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4397 (ordinaryHeadBands% 4397,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1610 Rebate800OrdinaryScanReads1608To1610.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1610<headSlot k) (high : headSlot k≤1612) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1611 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1612 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1611=4397 by decide +kernel] at lower
  rw [show firstHeadScore 1612=4401 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4397≤k := lower.trans starts
  have beforeEnd : k<4409 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1610 1612
    Rebate800OrdinaryScanReads1608To1610.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1610To1612

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1612To1614

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1613

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14233,.truncation 4⟩, ⟨22323,.truncation 2⟩, ⟨23046,.fallback⟩, ⟨29533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18643,.truncation 3⟩, ⟨25928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14233,.truncation 4⟩, ⟨21143,.truncation 2⟩, ⟨22323,.neighbor⟩, ⟨23047,.truncation 2⟩, ⟨30333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17395,.truncation 3⟩, ⟨18643,.neighbor⟩, ⟨25544,.truncation 1⟩, ⟨25928,.neighbor⟩, ⟨26728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14232,.truncation 4⟩, ⟨21143,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17364,.truncation 3⟩, ⟨18643,.neighbor⟩, ⟨25544,.truncation 1⟩, ⟨26728,.neighbor⟩, ⟨27449,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21143,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18643,.neighbor⟩, ⟨25544,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22323,23046)]
  | _, _ => []

end Stage1613

namespace Stage1614

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14216,.truncation 4⟩, ⟨22311,.truncation 2⟩, ⟨23038,.fallback⟩, ⟨29529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18630,.truncation 3⟩, ⟨25920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14214,.truncation 4⟩, ⟨21131,.truncation 2⟩, ⟨22311,.neighbor⟩, ⟨23039,.truncation 2⟩, ⟨30329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17380,.truncation 3⟩, ⟨18630,.neighbor⟩, ⟨25536,.truncation 1⟩, ⟨25920,.neighbor⟩, ⟨26720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14213,.truncation 4⟩, ⟨21131,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17348,.truncation 3⟩, ⟨17352,.neighbor⟩, ⟨17353,.truncation 3⟩, ⟨18630,.neighbor⟩, ⟨25536,.truncation 1⟩, ⟨26720,.neighbor⟩, ⟨27444,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21131,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18630,.neighbor⟩, ⟨25536,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22311,23038)]
  | _, _ => []

end Stage1614

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1613.overrides,Stage1613.pieces⟩,Stage1613.quadraticRuns⟩,Stage1613.fullRuns⟩, ⟨⟨⟨Stage1614.overrides,Stage1614.pieces⟩,Stage1614.quadraticRuns⟩,Stage1614.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1614 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4405 (ordinaryHeadBands% 4405,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1612 Rebate800OrdinaryScanReads1610To1612.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1612<headSlot k) (high : headSlot k≤1614) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1613 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1614 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1613=4405 by decide +kernel] at lower
  rw [show firstHeadScore 1614=4409 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4405≤k := lower.trans starts
  have beforeEnd : k<4417 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1612 1614
    Rebate800OrdinaryScanReads1610To1612.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1612To1614

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1614To1616

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1615

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14200,.truncation 4⟩, ⟨22299,.truncation 2⟩, ⟨23027,.fallback⟩, ⟨29525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18616,.truncation 3⟩, ⟨25912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14198,.truncation 4⟩, ⟨21119,.truncation 2⟩, ⟨22299,.neighbor⟩, ⟨23028,.truncation 2⟩, ⟨30325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17366,.truncation 3⟩, ⟨17367,.neighbor⟩, ⟨17369,.truncation 3⟩, ⟨17370,.neighbor⟩, ⟨17371,.truncation 3⟩, ⟨18616,.neighbor⟩, ⟨25528,.truncation 1⟩, ⟨25912,.neighbor⟩, ⟨26712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14196,.truncation 4⟩, ⟨21119,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17333,.truncation 3⟩, ⟨18616,.neighbor⟩, ⟨25528,.truncation 1⟩, ⟨26712,.neighbor⟩, ⟨27440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21119,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18616,.neighbor⟩, ⟨25528,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22299,23027)]
  | _, _ => []

end Stage1615

namespace Stage1616

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14181,.truncation 4⟩, ⟨22287,.truncation 2⟩, ⟨23019,.fallback⟩, ⟨29521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18604,.truncation 3⟩, ⟨25904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14181,.truncation 4⟩, ⟨21107,.truncation 2⟩, ⟨22287,.neighbor⟩, ⟨23020,.truncation 2⟩, ⟨30321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17363,.truncation 3⟩, ⟨18604,.neighbor⟩, ⟨25520,.truncation 1⟩, ⟨25904,.neighbor⟩, ⟨26704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14180,.truncation 4⟩, ⟨21107,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17317,.truncation 3⟩, ⟨17318,.neighbor⟩, ⟨17319,.truncation 3⟩, ⟨17321,.neighbor⟩, ⟨17322,.truncation 3⟩, ⟨17324,.neighbor⟩, ⟨17325,.truncation 3⟩, ⟨17327,.neighbor⟩, ⟨17329,.truncation 3⟩, ⟨18604,.neighbor⟩, ⟨25520,.truncation 1⟩, ⟨26704,.neighbor⟩, ⟨27433,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21107,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18604,.neighbor⟩, ⟨25520,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22287,23019)]
  | _, _ => []

end Stage1616

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1615.overrides,Stage1615.pieces⟩,Stage1615.quadraticRuns⟩,Stage1615.fullRuns⟩, ⟨⟨⟨Stage1616.overrides,Stage1616.pieces⟩,Stage1616.quadraticRuns⟩,Stage1616.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1616 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4413 (ordinaryHeadBands% 4413,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1614 Rebate800OrdinaryScanReads1612To1614.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1614<headSlot k) (high : headSlot k≤1616) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1615 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1616 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1615=4413 by decide +kernel] at lower
  rw [show firstHeadScore 1616=4417 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4413≤k := lower.trans starts
  have beforeEnd : k<4425 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1614 1616
    Rebate800OrdinaryScanReads1612To1614.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1614To1616

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1616To1618

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1617

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14164,.truncation 4⟩, ⟨22275,.truncation 2⟩, ⟨23010,.fallback⟩, ⟨29517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18590,.truncation 3⟩, ⟨25896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14163,.truncation 4⟩, ⟨21095,.truncation 2⟩, ⟨22275,.neighbor⟩, ⟨23011,.truncation 2⟩, ⟨30317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17347,.truncation 3⟩, ⟨18590,.neighbor⟩, ⟨25512,.truncation 1⟩, ⟨25896,.neighbor⟩, ⟨26696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14161,.truncation 4⟩, ⟨21095,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17315,.truncation 3⟩, ⟨18590,.neighbor⟩, ⟨25512,.truncation 1⟩, ⟨26696,.neighbor⟩, ⟨27429,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21095,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18590,.neighbor⟩, ⟨25512,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22275,23010)]
  | _, _ => []

end Stage1617

namespace Stage1618

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14148,.truncation 4⟩, ⟨22263,.truncation 2⟩, ⟨22999,.fallback⟩, ⟨29513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18576,.truncation 3⟩, ⟨25888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14146,.truncation 4⟩, ⟨21083,.truncation 2⟩, ⟨22263,.neighbor⟩, ⟨23000,.truncation 2⟩, ⟨30313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17331,.truncation 3⟩, ⟨18576,.neighbor⟩, ⟨25504,.truncation 1⟩, ⟨25888,.neighbor⟩, ⟨26688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14145,.truncation 4⟩, ⟨21083,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17300,.truncation 3⟩, ⟨18576,.neighbor⟩, ⟨25504,.truncation 1⟩, ⟨26688,.neighbor⟩, ⟨27424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21083,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18576,.neighbor⟩, ⟨25504,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22263,22999)]
  | _, _ => []

end Stage1618

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1617.overrides,Stage1617.pieces⟩,Stage1617.quadraticRuns⟩,Stage1617.fullRuns⟩, ⟨⟨⟨Stage1618.overrides,Stage1618.pieces⟩,Stage1618.quadraticRuns⟩,Stage1618.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1618 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4421 (ordinaryHeadBands% 4421,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1616 Rebate800OrdinaryScanReads1614To1616.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1616<headSlot k) (high : headSlot k≤1618) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1617 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1618 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1617=4421 by decide +kernel] at lower
  rw [show firstHeadScore 1618=4425 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4421≤k := lower.trans starts
  have beforeEnd : k<4433 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1616 1618
    Rebate800OrdinaryScanReads1614To1616.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1616To1618

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1618To1620

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1619

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14129,.truncation 4⟩, ⟨22251,.truncation 2⟩, ⟨22991,.fallback⟩, ⟨29509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18564,.truncation 3⟩, ⟨25880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14129,.truncation 4⟩, ⟨21071,.truncation 2⟩, ⟨22251,.neighbor⟩, ⟨22992,.truncation 2⟩, ⟨30309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17316,.truncation 3⟩, ⟨18564,.neighbor⟩, ⟨25496,.truncation 1⟩, ⟨25880,.neighbor⟩, ⟨26680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14128,.truncation 4⟩, ⟨21071,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17284,.truncation 3⟩, ⟨18564,.neighbor⟩, ⟨25496,.truncation 1⟩, ⟨26680,.neighbor⟩, ⟨27417,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21071,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18564,.neighbor⟩, ⟨25496,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22251,22991)]
  | _, _ => []

end Stage1619

namespace Stage1620

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14112,.truncation 4⟩, ⟨22239,.truncation 2⟩, ⟨22983,.fallback⟩, ⟨29505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18550,.truncation 3⟩, ⟨25872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14111,.truncation 4⟩, ⟨21059,.truncation 2⟩, ⟨22239,.neighbor⟩, ⟨22983,.truncation 2⟩, ⟨30305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17301,.truncation 3⟩, ⟨18550,.neighbor⟩, ⟨25488,.truncation 1⟩, ⟨25872,.neighbor⟩, ⟨26672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14109,.truncation 4⟩, ⟨21059,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17269,.truncation 3⟩, ⟨18550,.neighbor⟩, ⟨25488,.truncation 1⟩, ⟨26672,.neighbor⟩, ⟨27413,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21059,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18550,.neighbor⟩, ⟨25488,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22239,22983)]
  | _, _ => []

end Stage1620

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1619.overrides,Stage1619.pieces⟩,Stage1619.quadraticRuns⟩,Stage1619.fullRuns⟩, ⟨⟨⟨Stage1620.overrides,Stage1620.pieces⟩,Stage1620.quadraticRuns⟩,Stage1620.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1620 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4429 (ordinaryHeadBands% 4429,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1618 Rebate800OrdinaryScanReads1616To1618.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1618<headSlot k) (high : headSlot k≤1620) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1619 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1620 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1619=4429 by decide +kernel] at lower
  rw [show firstHeadScore 1620=4433 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4429≤k := lower.trans starts
  have beforeEnd : k<4441 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1618 1620
    Rebate800OrdinaryScanReads1616To1618.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1618To1620

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1620To1622

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1621

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14096,.truncation 4⟩, ⟨22227,.truncation 2⟩, ⟨22972,.fallback⟩, ⟨29501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18537,.truncation 3⟩, ⟨25864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14095,.truncation 4⟩, ⟨21047,.truncation 2⟩, ⟨22227,.neighbor⟩, ⟨22973,.truncation 2⟩, ⟨30301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17286,.truncation 3⟩, ⟨17287,.neighbor⟩, ⟨17289,.truncation 3⟩, ⟨17291,.neighbor⟩, ⟨17292,.truncation 3⟩, ⟨17295,.neighbor⟩, ⟨17296,.truncation 3⟩, ⟨18537,.neighbor⟩, ⟨25480,.truncation 1⟩, ⟨25864,.neighbor⟩, ⟨26664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14093,.truncation 4⟩, ⟨21047,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17254,.truncation 3⟩, ⟨17255,.neighbor⟩, ⟨17258,.truncation 3⟩, ⟨17259,.neighbor⟩, ⟨17260,.truncation 3⟩, ⟨17262,.neighbor⟩, ⟨17263,.truncation 3⟩, ⟨18537,.neighbor⟩, ⟨25480,.truncation 1⟩, ⟨26664,.neighbor⟩, ⟨27408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21047,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18537,.neighbor⟩, ⟨25480,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22227,22972)]
  | _, _ => []

end Stage1621

namespace Stage1622

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14077,.truncation 4⟩, ⟨22215,.truncation 2⟩, ⟨22963,.fallback⟩, ⟨29497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18525,.truncation 3⟩, ⟨25856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14077,.truncation 4⟩, ⟨21035,.truncation 2⟩, ⟨22215,.neighbor⟩, ⟨22964,.truncation 2⟩, ⟨30297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17283,.truncation 3⟩, ⟨18525,.neighbor⟩, ⟨25472,.truncation 1⟩, ⟨25856,.neighbor⟩, ⟨26656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14077,.truncation 4⟩, ⟨21035,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17250,.truncation 3⟩, ⟨18525,.neighbor⟩, ⟨25472,.truncation 1⟩, ⟨26656,.neighbor⟩, ⟨27402,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21035,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18525,.neighbor⟩, ⟨25472,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22215,22963)]
  | _, _ => []

end Stage1622

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1621.overrides,Stage1621.pieces⟩,Stage1621.quadraticRuns⟩,Stage1621.fullRuns⟩, ⟨⟨⟨Stage1622.overrides,Stage1622.pieces⟩,Stage1622.quadraticRuns⟩,Stage1622.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1622 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4437 (ordinaryHeadBands% 4437,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1620 Rebate800OrdinaryScanReads1618To1620.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1620<headSlot k) (high : headSlot k≤1622) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1621 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1622 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1621=4437 by decide +kernel] at lower
  rw [show firstHeadScore 1622=4441 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4437≤k := lower.trans starts
  have beforeEnd : k<4449 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1620 1622
    Rebate800OrdinaryScanReads1618To1620.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1620To1622

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1622To1624

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1623

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14061,.truncation 4⟩, ⟨22203,.truncation 2⟩, ⟨22955,.fallback⟩, ⟨29493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18510,.truncation 3⟩, ⟨25848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14059,.truncation 4⟩, ⟨21023,.truncation 2⟩, ⟨22203,.neighbor⟩, ⟨22955,.truncation 2⟩, ⟨30293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17267,.truncation 3⟩, ⟨18510,.neighbor⟩, ⟨25464,.truncation 1⟩, ⟨25848,.neighbor⟩, ⟨26648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14058,.truncation 4⟩, ⟨21023,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17236,.truncation 3⟩, ⟨18510,.neighbor⟩, ⟨25464,.truncation 1⟩, ⟨26648,.neighbor⟩, ⟨27398,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21023,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18510,.neighbor⟩, ⟨25464,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22203,22955)]
  | _, _ => []

end Stage1623

namespace Stage1624

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14045,.truncation 4⟩, ⟨22191,.truncation 2⟩, ⟨22944,.fallback⟩, ⟨29489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18497,.truncation 3⟩, ⟨25840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14043,.truncation 4⟩, ⟨21011,.truncation 2⟩, ⟨22191,.neighbor⟩, ⟨22945,.truncation 2⟩, ⟨30289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17252,.truncation 3⟩, ⟨18497,.neighbor⟩, ⟨25456,.truncation 1⟩, ⟨25840,.neighbor⟩, ⟨26640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14041,.truncation 4⟩, ⟨21011,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17220,.truncation 3⟩, ⟨18497,.neighbor⟩, ⟨25456,.truncation 1⟩, ⟨26640,.neighbor⟩, ⟨27392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21011,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18497,.neighbor⟩, ⟨25456,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22191,22944)]
  | _, _ => []

end Stage1624

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1623.overrides,Stage1623.pieces⟩,Stage1623.quadraticRuns⟩,Stage1623.fullRuns⟩, ⟨⟨⟨Stage1624.overrides,Stage1624.pieces⟩,Stage1624.quadraticRuns⟩,Stage1624.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1624 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4445 (ordinaryHeadBands% 4445,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1622 Rebate800OrdinaryScanReads1620To1622.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1622<headSlot k) (high : headSlot k≤1624) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1623 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1624 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1623=4445 by decide +kernel] at lower
  rw [show firstHeadScore 1624=4449 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4445≤k := lower.trans starts
  have beforeEnd : k<4457 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1622 1624
    Rebate800OrdinaryScanReads1620To1622.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1622To1624

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1624To1626

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1625

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14025,.truncation 4⟩, ⟨22179,.truncation 2⟩, ⟨22936,.fallback⟩, ⟨29485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18485,.truncation 3⟩, ⟨25832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14025,.truncation 4⟩, ⟨20999,.truncation 2⟩, ⟨22179,.neighbor⟩, ⟨22937,.truncation 2⟩, ⟨30285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17237,.truncation 3⟩, ⟨17243,.neighbor⟩, ⟨17245,.truncation 3⟩, ⟨18485,.neighbor⟩, ⟨25448,.truncation 1⟩, ⟨25832,.neighbor⟩, ⟨26632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14025,.truncation 4⟩, ⟨20999,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17204,.truncation 3⟩, ⟨18485,.neighbor⟩, ⟨25448,.truncation 1⟩, ⟨26632,.neighbor⟩, ⟨27386,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20999,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18485,.neighbor⟩, ⟨25448,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22179,22936)]
  | _, _ => []

end Stage1625

namespace Stage1626

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14009,.truncation 4⟩, ⟨22167,.truncation 2⟩, ⟨22927,.fallback⟩, ⟨29481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18470,.truncation 3⟩, ⟨25824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14008,.truncation 4⟩, ⟨20987,.truncation 2⟩, ⟨22167,.neighbor⟩, ⟨22927,.truncation 2⟩, ⟨30281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17222,.truncation 3⟩, ⟨17226,.neighbor⟩, ⟨17227,.truncation 3⟩, ⟨18470,.neighbor⟩, ⟨25440,.truncation 1⟩, ⟨25824,.neighbor⟩, ⟨26624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14006,.truncation 4⟩, ⟨20987,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17189,.truncation 3⟩, ⟨18470,.neighbor⟩, ⟨25440,.truncation 1⟩, ⟨26624,.neighbor⟩, ⟨27382,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20987,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18470,.neighbor⟩, ⟨25440,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22167,22927)]
  | _, _ => []

end Stage1626

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1625.overrides,Stage1625.pieces⟩,Stage1625.quadraticRuns⟩,Stage1625.fullRuns⟩, ⟨⟨⟨Stage1626.overrides,Stage1626.pieces⟩,Stage1626.quadraticRuns⟩,Stage1626.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1626 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4453 (ordinaryHeadBands% 4453,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1624 Rebate800OrdinaryScanReads1622To1624.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1624<headSlot k) (high : headSlot k≤1626) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1625 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1626 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1625=4453 by decide +kernel] at lower
  rw [show firstHeadScore 1626=4457 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4453≤k := lower.trans starts
  have beforeEnd : k<4465 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1624 1626
    Rebate800OrdinaryScanReads1622To1624.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1624To1626

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1626To1628

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1627

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13993,.truncation 4⟩, ⟨22155,.truncation 2⟩, ⟨22917,.fallback⟩, ⟨29477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18458,.truncation 3⟩, ⟨25816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13991,.truncation 4⟩, ⟨20975,.truncation 2⟩, ⟨22155,.neighbor⟩, ⟨22918,.truncation 2⟩, ⟨30277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17212,.truncation 3⟩, ⟨17214,.neighbor⟩, ⟨17217,.truncation 3⟩, ⟨18458,.neighbor⟩, ⟨25432,.truncation 1⟩, ⟨25816,.neighbor⟩, ⟨26616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13990,.truncation 4⟩, ⟨20975,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17173,.truncation 3⟩, ⟨17174,.neighbor⟩, ⟨17178,.truncation 3⟩, ⟨18458,.neighbor⟩, ⟨25432,.truncation 1⟩, ⟨26616,.neighbor⟩, ⟨27376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20975,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18458,.neighbor⟩, ⟨25432,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22155,22917)]
  | _, _ => []

end Stage1627

namespace Stage1628

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13974,.truncation 4⟩, ⟨22143,.truncation 2⟩, ⟨22908,.fallback⟩, ⟨29473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18445,.truncation 3⟩, ⟨25808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13973,.truncation 4⟩, ⟨20963,.truncation 2⟩, ⟨22143,.neighbor⟩, ⟨22909,.truncation 2⟩, ⟨30273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17203,.truncation 3⟩, ⟨18445,.neighbor⟩, ⟨25424,.truncation 1⟩, ⟨25808,.neighbor⟩, ⟨26608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13973,.truncation 4⟩, ⟨20963,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17157,.truncation 3⟩, ⟨17158,.neighbor⟩, ⟨17169,.truncation 3⟩, ⟨17170,.neighbor⟩, ⟨17171,.truncation 3⟩, ⟨18445,.neighbor⟩, ⟨25424,.truncation 1⟩, ⟨26608,.neighbor⟩, ⟨27371,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20963,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18445,.neighbor⟩, ⟨25424,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22143,22908)]
  | _, _ => []

end Stage1628

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1627.overrides,Stage1627.pieces⟩,Stage1627.quadraticRuns⟩,Stage1627.fullRuns⟩, ⟨⟨⟨Stage1628.overrides,Stage1628.pieces⟩,Stage1628.quadraticRuns⟩,Stage1628.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1628 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4461 (ordinaryHeadBands% 4461,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1626 Rebate800OrdinaryScanReads1624To1626.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1626<headSlot k) (high : headSlot k≤1628) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1627 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1628 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1627=4461 by decide +kernel] at lower
  rw [show firstHeadScore 1628=4465 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4461≤k := lower.trans starts
  have beforeEnd : k<4473 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1626 1628
    Rebate800OrdinaryScanReads1624To1626.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1626To1628

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1628To1630

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1629

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13957,.truncation 4⟩, ⟨22131,.truncation 2⟩, ⟨22899,.fallback⟩, ⟨29469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18430,.truncation 3⟩, ⟨25800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13956,.truncation 4⟩, ⟨20951,.truncation 2⟩, ⟨22131,.neighbor⟩, ⟨22899,.truncation 2⟩, ⟨30269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17188,.truncation 3⟩, ⟨18430,.neighbor⟩, ⟨25416,.truncation 1⟩, ⟨25800,.neighbor⟩, ⟨26600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13954,.truncation 4⟩, ⟨20951,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17156,.truncation 3⟩, ⟨18430,.neighbor⟩, ⟨25416,.truncation 1⟩, ⟨26600,.neighbor⟩, ⟨27367,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20951,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18430,.neighbor⟩, ⟨25416,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22131,22899)]
  | _, _ => []

end Stage1629

namespace Stage1630

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13941,.truncation 4⟩, ⟨22119,.truncation 2⟩, ⟨22889,.fallback⟩, ⟨29465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18418,.truncation 3⟩, ⟨25792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13940,.truncation 4⟩, ⟨20939,.truncation 2⟩, ⟨22119,.neighbor⟩, ⟨22890,.truncation 2⟩, ⟨30265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17172,.truncation 3⟩, ⟨17174,.neighbor⟩, ⟨17175,.truncation 3⟩, ⟨18418,.neighbor⟩, ⟨25408,.truncation 1⟩, ⟨25792,.neighbor⟩, ⟨26592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13938,.truncation 4⟩, ⟨20939,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17140,.truncation 3⟩, ⟨18418,.neighbor⟩, ⟨25408,.truncation 1⟩, ⟨26592,.neighbor⟩, ⟨27360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20939,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18418,.neighbor⟩, ⟨25408,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22119,22889)]
  | _, _ => []

end Stage1630

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1629.overrides,Stage1629.pieces⟩,Stage1629.quadraticRuns⟩,Stage1629.fullRuns⟩, ⟨⟨⟨Stage1630.overrides,Stage1630.pieces⟩,Stage1630.quadraticRuns⟩,Stage1630.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1630 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4469 (ordinaryHeadBands% 4469,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1628 Rebate800OrdinaryScanReads1626To1628.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1628<headSlot k) (high : headSlot k≤1630) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1629 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1630 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1629=4469 by decide +kernel] at lower
  rw [show firstHeadScore 1630=4473 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4469≤k := lower.trans starts
  have beforeEnd : k<4481 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1628 1630
    Rebate800OrdinaryScanReads1626To1628.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1628To1630

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1630To1632

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1631

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13922,.truncation 4⟩, ⟨22107,.truncation 2⟩, ⟨22881,.fallback⟩, ⟨29461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18406,.truncation 3⟩, ⟨25784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13921,.truncation 4⟩, ⟨20927,.truncation 2⟩, ⟨22107,.neighbor⟩, ⟨22882,.truncation 2⟩, ⟨30261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17157,.truncation 3⟩, ⟨17159,.neighbor⟩, ⟨17160,.truncation 3⟩, ⟨18406,.neighbor⟩, ⟨25400,.truncation 1⟩, ⟨25784,.neighbor⟩, ⟨26584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13921,.truncation 4⟩, ⟨20927,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17124,.truncation 3⟩, ⟨18406,.neighbor⟩, ⟨25400,.truncation 1⟩, ⟨26584,.neighbor⟩, ⟨27355,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20927,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18406,.neighbor⟩, ⟨25400,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22107,22881)]
  | _, _ => []

end Stage1631

namespace Stage1632

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13906,.truncation 4⟩, ⟨22095,.truncation 2⟩, ⟨22871,.fallback⟩, ⟨29457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18391,.truncation 3⟩, ⟨25776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13904,.truncation 4⟩, ⟨20915,.truncation 2⟩, ⟨22095,.neighbor⟩, ⟨22871,.truncation 2⟩, ⟨30257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17146,.truncation 3⟩, ⟨17149,.neighbor⟩, ⟨17150,.truncation 3⟩, ⟨17153,.neighbor⟩, ⟨17155,.truncation 3⟩, ⟨18391,.neighbor⟩, ⟨25392,.truncation 1⟩, ⟨25776,.neighbor⟩, ⟨26576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13903,.truncation 4⟩, ⟨20915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17109,.truncation 3⟩, ⟨17110,.neighbor⟩, ⟨17111,.truncation 3⟩, ⟨18391,.neighbor⟩, ⟨25392,.truncation 1⟩, ⟨26576,.neighbor⟩, ⟨27351,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18391,.neighbor⟩, ⟨25392,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22095,22871)]
  | _, _ => []

end Stage1632

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1631.overrides,Stage1631.pieces⟩,Stage1631.quadraticRuns⟩,Stage1631.fullRuns⟩, ⟨⟨⟨Stage1632.overrides,Stage1632.pieces⟩,Stage1632.quadraticRuns⟩,Stage1632.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1632 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4477 (ordinaryHeadBands% 4477,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1630 Rebate800OrdinaryScanReads1628To1630.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1630<headSlot k) (high : headSlot k≤1632) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1631 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1632 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1631=4477 by decide +kernel] at lower
  rw [show firstHeadScore 1632=4481 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4477≤k := lower.trans starts
  have beforeEnd : k<4489 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1630 1632
    Rebate800OrdinaryScanReads1628To1630.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1630To1632

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1632To1634

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1633

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13889,.truncation 4⟩, ⟨22083,.truncation 2⟩, ⟨22861,.fallback⟩, ⟨29453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18379,.truncation 3⟩, ⟨25768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13888,.truncation 4⟩, ⟨20903,.truncation 2⟩, ⟨22083,.neighbor⟩, ⟨22862,.truncation 2⟩, ⟨30253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17139,.truncation 3⟩, ⟨18379,.neighbor⟩, ⟨25384,.truncation 1⟩, ⟨25768,.neighbor⟩, ⟨26568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13886,.truncation 4⟩, ⟨20903,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17093,.truncation 3⟩, ⟨18379,.neighbor⟩, ⟨25384,.truncation 1⟩, ⟨26568,.neighbor⟩, ⟨27344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20903,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18379,.neighbor⟩, ⟨25384,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22083,22861)]
  | _, _ => []

end Stage1633

namespace Stage1634

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13871,.truncation 4⟩, ⟨22071,.truncation 2⟩, ⟨22853,.fallback⟩, ⟨29449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18366,.truncation 3⟩, ⟨25760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13869,.truncation 4⟩, ⟨20891,.truncation 2⟩, ⟨22071,.neighbor⟩, ⟨22854,.truncation 2⟩, ⟨30249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17124,.truncation 3⟩, ⟨18366,.neighbor⟩, ⟨25376,.truncation 1⟩, ⟨25760,.neighbor⟩, ⟨26560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13869,.truncation 4⟩, ⟨20891,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17086,.truncation 3⟩, ⟨17089,.neighbor⟩, ⟨17091,.truncation 3⟩, ⟨18366,.neighbor⟩, ⟨25376,.truncation 1⟩, ⟨26560,.neighbor⟩, ⟨27340,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20891,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18366,.neighbor⟩, ⟨25376,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22071,22853)]
  | _, _ => []

end Stage1634

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1633.overrides,Stage1633.pieces⟩,Stage1633.quadraticRuns⟩,Stage1633.fullRuns⟩, ⟨⟨⟨Stage1634.overrides,Stage1634.pieces⟩,Stage1634.quadraticRuns⟩,Stage1634.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1634 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4485 (ordinaryHeadBands% 4485,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1632 Rebate800OrdinaryScanReads1630To1632.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1632<headSlot k) (high : headSlot k≤1634) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1633 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1634 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1633=4485 by decide +kernel] at lower
  rw [show firstHeadScore 1634=4489 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4485≤k := lower.trans starts
  have beforeEnd : k<4497 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1632 1634
    Rebate800OrdinaryScanReads1630To1632.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1632To1634

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1634To1636

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1635

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13854,.truncation 4⟩, ⟨22059,.truncation 2⟩, ⟨22843,.fallback⟩, ⟨29445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18351,.truncation 3⟩, ⟨25752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13853,.truncation 4⟩, ⟨20879,.truncation 2⟩, ⟨22059,.neighbor⟩, ⟨22843,.truncation 2⟩, ⟨30245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17109,.truncation 3⟩, ⟨18351,.neighbor⟩, ⟨25368,.truncation 1⟩, ⟨25752,.neighbor⟩, ⟨26552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13851,.truncation 4⟩, ⟨20879,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17075,.truncation 3⟩, ⟨18351,.neighbor⟩, ⟨25368,.truncation 1⟩, ⟨26552,.neighbor⟩, ⟨27335,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20879,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18351,.neighbor⟩, ⟨25368,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22059,22843)]
  | _, _ => []

end Stage1635

namespace Stage1636

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13837,.truncation 4⟩, ⟨22047,.truncation 2⟩, ⟨22834,.fallback⟩, ⟨29441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18339,.truncation 3⟩, ⟨25744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13836,.truncation 4⟩, ⟨20867,.truncation 2⟩, ⟨22047,.neighbor⟩, ⟨22835,.truncation 2⟩, ⟨30241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17093,.truncation 3⟩, ⟨18339,.neighbor⟩, ⟨25360,.truncation 1⟩, ⟨25744,.neighbor⟩, ⟨26544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13835,.truncation 4⟩, ⟨20867,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17060,.truncation 3⟩, ⟨18339,.neighbor⟩, ⟨25360,.truncation 1⟩, ⟨26544,.neighbor⟩, ⟨27328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20867,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18339,.neighbor⟩, ⟨25360,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22047,22834)]
  | _, _ => []

end Stage1636

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1635.overrides,Stage1635.pieces⟩,Stage1635.quadraticRuns⟩,Stage1635.fullRuns⟩, ⟨⟨⟨Stage1636.overrides,Stage1636.pieces⟩,Stage1636.quadraticRuns⟩,Stage1636.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1636 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4493 (ordinaryHeadBands% 4493,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1634 Rebate800OrdinaryScanReads1632To1634.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1634<headSlot k) (high : headSlot k≤1636) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1635 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1636 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1635=4493 by decide +kernel] at lower
  rw [show firstHeadScore 1636=4497 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4493≤k := lower.trans starts
  have beforeEnd : k<4505 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1634 1636
    Rebate800OrdinaryScanReads1632To1634.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1634To1636

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1636To1638

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1637

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13819,.truncation 4⟩, ⟨22035,.truncation 2⟩, ⟨22826,.fallback⟩, ⟨29437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18326,.truncation 3⟩, ⟨25736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13817,.truncation 4⟩, ⟨20855,.truncation 2⟩, ⟨22035,.neighbor⟩, ⟨22827,.truncation 2⟩, ⟨30237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17079,.truncation 3⟩, ⟨17080,.neighbor⟩, ⟨17085,.truncation 3⟩, ⟨18326,.neighbor⟩, ⟨25352,.truncation 1⟩, ⟨25736,.neighbor⟩, ⟨26536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13817,.truncation 4⟩, ⟨20855,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17045,.truncation 3⟩, ⟨18326,.neighbor⟩, ⟨25352,.truncation 1⟩, ⟨26536,.neighbor⟩, ⟨27324,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20855,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18326,.neighbor⟩, ⟨25352,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22035,22826)]
  | _, _ => []

end Stage1637

namespace Stage1638

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13803,.truncation 4⟩, ⟨22023,.truncation 2⟩, ⟨22815,.fallback⟩, ⟨29433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18312,.truncation 3⟩, ⟨25728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13801,.truncation 4⟩, ⟨20843,.truncation 2⟩, ⟨22023,.neighbor⟩, ⟨22816,.truncation 2⟩, ⟨30233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17075,.truncation 3⟩, ⟨18312,.neighbor⟩, ⟨25344,.truncation 1⟩, ⟨25728,.neighbor⟩, ⟨26528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13799,.truncation 4⟩, ⟨20843,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17029,.truncation 3⟩, ⟨17033,.neighbor⟩, ⟨17034,.truncation 3⟩, ⟨18312,.neighbor⟩, ⟨25344,.truncation 1⟩, ⟨26528,.neighbor⟩, ⟨27320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20843,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18312,.neighbor⟩, ⟨25344,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22023,22815)]
  | _, _ => []

end Stage1638

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1637.overrides,Stage1637.pieces⟩,Stage1637.quadraticRuns⟩,Stage1637.fullRuns⟩, ⟨⟨⟨Stage1638.overrides,Stage1638.pieces⟩,Stage1638.quadraticRuns⟩,Stage1638.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1638 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4501 (ordinaryHeadBands% 4501,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1636 Rebate800OrdinaryScanReads1634To1636.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1636<headSlot k) (high : headSlot k≤1638) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1637 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1638 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1637=4501 by decide +kernel] at lower
  rw [show firstHeadScore 1638=4505 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4501≤k := lower.trans starts
  have beforeEnd : k<4513 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1636 1638
    Rebate800OrdinaryScanReads1634To1636.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1636To1638

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1638To1640

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1639

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13785,.truncation 4⟩, ⟨22011,.truncation 2⟩, ⟨22806,.fallback⟩, ⟨29429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18300,.truncation 3⟩, ⟨25720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13785,.truncation 4⟩, ⟨20831,.truncation 2⟩, ⟨22011,.neighbor⟩, ⟨22807,.truncation 2⟩, ⟨30229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17059,.truncation 3⟩, ⟨18300,.neighbor⟩, ⟨25336,.truncation 1⟩, ⟨25720,.neighbor⟩, ⟨26520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13783,.truncation 4⟩, ⟨20831,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17015,.truncation 3⟩, ⟨17016,.neighbor⟩, ⟨17017,.truncation 3⟩, ⟨17018,.neighbor⟩, ⟨17021,.truncation 3⟩, ⟨17022,.neighbor⟩, ⟨17024,.truncation 3⟩, ⟨17025,.neighbor⟩, ⟨17026,.truncation 3⟩, ⟨18300,.neighbor⟩, ⟨25336,.truncation 1⟩, ⟨26520,.neighbor⟩, ⟨27313,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20831,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18300,.neighbor⟩, ⟨25336,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22011,22806)]
  | _, _ => []

end Stage1639

namespace Stage1640

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13767,.truncation 4⟩, ⟨21999,.truncation 2⟩, ⟨22798,.fallback⟩, ⟨29425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18286,.truncation 3⟩, ⟨25712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13766,.truncation 4⟩, ⟨20819,.truncation 2⟩, ⟨21999,.neighbor⟩, ⟨22799,.truncation 2⟩, ⟨30225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17044,.truncation 3⟩, ⟨18286,.neighbor⟩, ⟨25328,.truncation 1⟩, ⟨25712,.neighbor⟩, ⟨26512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13765,.truncation 4⟩, ⟨20819,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17011,.truncation 3⟩, ⟨18286,.neighbor⟩, ⟨25328,.truncation 1⟩, ⟨26512,.neighbor⟩, ⟨27309,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20819,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18286,.neighbor⟩, ⟨25328,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21999,22798)]
  | _, _ => []

end Stage1640

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1639.overrides,Stage1639.pieces⟩,Stage1639.quadraticRuns⟩,Stage1639.fullRuns⟩, ⟨⟨⟨Stage1640.overrides,Stage1640.pieces⟩,Stage1640.quadraticRuns⟩,Stage1640.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1640.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4509 (ordinaryHeadBands% 4509,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1638 Rebate800OrdinaryScanReads1636To1638.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1638<headSlot k) (high : headSlot k≤1640) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1639 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1640 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1639=4509 by decide +kernel] at lower
  rw [show firstHeadScore 1640=4513 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4509≤k := lower.trans starts
  have beforeEnd : k<4521 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1638 1640
    Rebate800OrdinaryScanReads1636To1638.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1638To1640

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1608To1640

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1608 1640 Rebate800OrdinaryBoundary1608.packed Rebate800OrdinaryBoundary1640.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1608To1610.block).append Rebate800OrdinaryScanReads1610To1612.block).append Rebate800OrdinaryScanReads1612To1614.block).append Rebate800OrdinaryScanReads1614To1616.block).append Rebate800OrdinaryScanReads1616To1618.block).append Rebate800OrdinaryScanReads1618To1620.block).append Rebate800OrdinaryScanReads1620To1622.block).append Rebate800OrdinaryScanReads1622To1624.block).append Rebate800OrdinaryScanReads1624To1626.block).append Rebate800OrdinaryScanReads1626To1628.block).append Rebate800OrdinaryScanReads1628To1630.block).append Rebate800OrdinaryScanReads1630To1632.block).append Rebate800OrdinaryScanReads1632To1634.block).append Rebate800OrdinaryScanReads1634To1636.block).append Rebate800OrdinaryScanReads1636To1638.block).append Rebate800OrdinaryScanReads1638To1640.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1608To1640
