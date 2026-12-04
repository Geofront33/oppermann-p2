import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1992
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2024

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1992To1993

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1993

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30417,31213)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7513,.truncation 4⟩, ⟨17763,.truncation 2⟩, ⟨19371,.fallback⟩, ⟨28013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12638,.truncation 3⟩, ⟨22888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16583,.truncation 2⟩, ⟨17763,.neighbor⟩, ⟨18563,.truncation 2⟩, ⟨19371,.fallback⟩, ⟨28813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13438,.truncation 3⟩, ⟨22504,.truncation 1⟩, ⟨22888,.neighbor⟩, ⟨23688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18563,.neighbor⟩, ⟨19363,.truncation 2⟩, ⟨19371,.fallback⟩, ⟨29613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22504,.truncation 1⟩, ⟨23688,.neighbor⟩, ⟨24488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24488,.neighbor⟩, ⟨25288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17763,19371)]
  | 1, true => [(18563,19371)]
  | 2, true => [(19363,19371)]
  | _, _ => []

end Stage1993

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1993.overrides,Stage1993.pieces⟩,Stage1993.quadraticRuns⟩,Stage1993.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1993 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5925 (ordinaryHeadBands% 5925,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1992 Rebate800OrdinaryBoundary1992.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1992<headSlot k) (high : headSlot k≤1993) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1993 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1993 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1993=5925 by decide +kernel] at lower
  rw [show firstHeadScore 1993=5925 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5925≤k := lower.trans starts
  have beforeEnd : k<5933 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1992 1993
    Rebate800OrdinaryBoundary1992.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1992To1993

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1993To1994

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1994

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30413,31209)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7493,.truncation 4⟩, ⟨17751,.truncation 2⟩, ⟨19359,.fallback⟩, ⟨28009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12622,.truncation 3⟩, ⟨22880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16571,.truncation 2⟩, ⟨17751,.neighbor⟩, ⟨18551,.truncation 2⟩, ⟨19359,.fallback⟩, ⟨28809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13422,.truncation 3⟩, ⟨22496,.truncation 1⟩, ⟨22880,.neighbor⟩, ⟨23680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18551,.neighbor⟩, ⟨19351,.truncation 2⟩, ⟨19359,.fallback⟩, ⟨29609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22496,.truncation 1⟩, ⟨23680,.neighbor⟩, ⟨24480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24480,.neighbor⟩, ⟨25280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17751,19359)]
  | 1, true => [(18551,19359)]
  | 2, true => [(19351,19359)]
  | _, _ => []

end Stage1994

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1994.overrides,Stage1994.pieces⟩,Stage1994.quadraticRuns⟩,Stage1994.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1994 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5929 (ordinaryHeadBands% 5929,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1993 Rebate800OrdinaryScanReads1992To1993.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1993<headSlot k) (high : headSlot k≤1994) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1994 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1994 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1994=5929 by decide +kernel] at lower
  rw [show firstHeadScore 1994=5929 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5929≤k := lower.trans starts
  have beforeEnd : k<5937 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1993 1994
    Rebate800OrdinaryScanReads1992To1993.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1993To1994

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1994To1995

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1995

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30409,31205)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7473,.truncation 4⟩, ⟨17739,.truncation 2⟩, ⟨19347,.fallback⟩, ⟨28005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12606,.truncation 3⟩, ⟨22872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16559,.truncation 2⟩, ⟨17739,.neighbor⟩, ⟨18539,.truncation 2⟩, ⟨19347,.fallback⟩, ⟨28805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13406,.truncation 3⟩, ⟨22488,.truncation 1⟩, ⟨22872,.neighbor⟩, ⟨23672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18539,.neighbor⟩, ⟨19339,.truncation 2⟩, ⟨19347,.fallback⟩, ⟨29605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22488,.truncation 1⟩, ⟨23672,.neighbor⟩, ⟨24472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24472,.neighbor⟩, ⟨25272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17739,19347)]
  | 1, true => [(18539,19347)]
  | 2, true => [(19339,19347)]
  | _, _ => []

end Stage1995

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1995.overrides,Stage1995.pieces⟩,Stage1995.quadraticRuns⟩,Stage1995.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1995 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5933 (ordinaryHeadBands% 5933,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1994 Rebate800OrdinaryScanReads1993To1994.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1994<headSlot k) (high : headSlot k≤1995) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1995 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1995 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1995=5933 by decide +kernel] at lower
  rw [show firstHeadScore 1995=5933 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5933≤k := lower.trans starts
  have beforeEnd : k<5941 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1994 1995
    Rebate800OrdinaryScanReads1993To1994.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1994To1995

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1995To1996

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1996

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30405,31201)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7453,.truncation 4⟩, ⟨17727,.truncation 2⟩, ⟨19335,.fallback⟩, ⟨28001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12590,.truncation 3⟩, ⟨22864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16547,.truncation 2⟩, ⟨17727,.neighbor⟩, ⟨18527,.truncation 2⟩, ⟨19335,.fallback⟩, ⟨28801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13390,.truncation 3⟩, ⟨22480,.truncation 1⟩, ⟨22864,.neighbor⟩, ⟨23664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18527,.neighbor⟩, ⟨19327,.truncation 2⟩, ⟨19335,.fallback⟩, ⟨29601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22480,.truncation 1⟩, ⟨23664,.neighbor⟩, ⟨24464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24464,.neighbor⟩, ⟨25264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17727,19335)]
  | 1, true => [(18527,19335)]
  | 2, true => [(19327,19335)]
  | _, _ => []

end Stage1996

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1996.overrides,Stage1996.pieces⟩,Stage1996.quadraticRuns⟩,Stage1996.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1996 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5937 (ordinaryHeadBands% 5937,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1995 Rebate800OrdinaryScanReads1994To1995.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1995<headSlot k) (high : headSlot k≤1996) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1996 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1996 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1996=5937 by decide +kernel] at lower
  rw [show firstHeadScore 1996=5937 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5937≤k := lower.trans starts
  have beforeEnd : k<5945 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1995 1996
    Rebate800OrdinaryScanReads1994To1995.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1995To1996

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1996To1997

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1997

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30401,31197)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7433,.truncation 4⟩, ⟨17715,.truncation 2⟩, ⟨19323,.fallback⟩, ⟨27997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12574,.truncation 3⟩, ⟨22856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16535,.truncation 2⟩, ⟨17715,.neighbor⟩, ⟨18515,.truncation 2⟩, ⟨19323,.fallback⟩, ⟨28797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13374,.truncation 3⟩, ⟨22472,.truncation 1⟩, ⟨22856,.neighbor⟩, ⟨23656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18515,.neighbor⟩, ⟨19315,.truncation 2⟩, ⟨19323,.fallback⟩, ⟨29597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22472,.truncation 1⟩, ⟨23656,.neighbor⟩, ⟨24456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24456,.neighbor⟩, ⟨25256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17715,19323)]
  | 1, true => [(18515,19323)]
  | 2, true => [(19315,19323)]
  | _, _ => []

end Stage1997

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1997.overrides,Stage1997.pieces⟩,Stage1997.quadraticRuns⟩,Stage1997.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1997 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5941 (ordinaryHeadBands% 5941,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1996 Rebate800OrdinaryScanReads1995To1996.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1996<headSlot k) (high : headSlot k≤1997) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1997 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1997 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1997=5941 by decide +kernel] at lower
  rw [show firstHeadScore 1997=5941 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5941≤k := lower.trans starts
  have beforeEnd : k<5949 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1996 1997
    Rebate800OrdinaryScanReads1995To1996.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1996To1997

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1997To1998

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1998

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30397,31193)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7413,.truncation 4⟩, ⟨17703,.truncation 2⟩, ⟨19311,.fallback⟩, ⟨27993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12558,.truncation 3⟩, ⟨22848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16523,.truncation 2⟩, ⟨17703,.neighbor⟩, ⟨18503,.truncation 2⟩, ⟨19311,.fallback⟩, ⟨28793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13358,.truncation 3⟩, ⟨22464,.truncation 1⟩, ⟨22848,.neighbor⟩, ⟨23648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18503,.neighbor⟩, ⟨19303,.truncation 2⟩, ⟨19311,.fallback⟩, ⟨29593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22464,.truncation 1⟩, ⟨23648,.neighbor⟩, ⟨24448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24448,.neighbor⟩, ⟨25248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17703,19311)]
  | 1, true => [(18503,19311)]
  | 2, true => [(19303,19311)]
  | _, _ => []

end Stage1998

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1998.overrides,Stage1998.pieces⟩,Stage1998.quadraticRuns⟩,Stage1998.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1998 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5945 (ordinaryHeadBands% 5945,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1997 Rebate800OrdinaryScanReads1996To1997.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1997<headSlot k) (high : headSlot k≤1998) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1998 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1998 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1998=5945 by decide +kernel] at lower
  rw [show firstHeadScore 1998=5945 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5945≤k := lower.trans starts
  have beforeEnd : k<5953 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1997 1998
    Rebate800OrdinaryScanReads1996To1997.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1997To1998

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1998To1999

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1999

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30393,31189)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7393,.truncation 4⟩, ⟨17691,.truncation 2⟩, ⟨19299,.fallback⟩, ⟨27989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12542,.truncation 3⟩, ⟨22840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16511,.truncation 2⟩, ⟨17691,.neighbor⟩, ⟨18491,.truncation 2⟩, ⟨19299,.fallback⟩, ⟨28789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13342,.truncation 3⟩, ⟨22456,.truncation 1⟩, ⟨22840,.neighbor⟩, ⟨23640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18491,.neighbor⟩, ⟨19291,.truncation 2⟩, ⟨19299,.fallback⟩, ⟨29589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22456,.truncation 1⟩, ⟨23640,.neighbor⟩, ⟨24440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24440,.neighbor⟩, ⟨25240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17691,19299)]
  | 1, true => [(18491,19299)]
  | 2, true => [(19291,19299)]
  | _, _ => []

end Stage1999

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1999.overrides,Stage1999.pieces⟩,Stage1999.quadraticRuns⟩,Stage1999.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1999 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5949 (ordinaryHeadBands% 5949,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1998 Rebate800OrdinaryScanReads1997To1998.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1998<headSlot k) (high : headSlot k≤1999) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1999 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1999 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1999=5949 by decide +kernel] at lower
  rw [show firstHeadScore 1999=5949 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5949≤k := lower.trans starts
  have beforeEnd : k<5957 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1998 1999
    Rebate800OrdinaryScanReads1997To1998.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1998To1999

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1999To2000

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2000

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30389,31185)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7373,.truncation 4⟩, ⟨17679,.truncation 2⟩, ⟨19287,.fallback⟩, ⟨27985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12526,.truncation 3⟩, ⟨22832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16499,.truncation 2⟩, ⟨17679,.neighbor⟩, ⟨18479,.truncation 2⟩, ⟨19287,.fallback⟩, ⟨28785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13326,.truncation 3⟩, ⟨22448,.truncation 1⟩, ⟨22832,.neighbor⟩, ⟨23632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18479,.neighbor⟩, ⟨19279,.truncation 2⟩, ⟨19287,.fallback⟩, ⟨29585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22448,.truncation 1⟩, ⟨23632,.neighbor⟩, ⟨24432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24432,.neighbor⟩, ⟨25232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17679,19287)]
  | 1, true => [(18479,19287)]
  | 2, true => [(19279,19287)]
  | _, _ => []

end Stage2000

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2000.overrides,Stage2000.pieces⟩,Stage2000.quadraticRuns⟩,Stage2000.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2000 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5953 (ordinaryHeadBands% 5953,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1999 Rebate800OrdinaryScanReads1998To1999.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1999<headSlot k) (high : headSlot k≤2000) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2000 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2000 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2000=5953 by decide +kernel] at lower
  rw [show firstHeadScore 2000=5953 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5953≤k := lower.trans starts
  have beforeEnd : k<5961 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1999 2000
    Rebate800OrdinaryScanReads1998To1999.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1999To2000

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2000To2001

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2001

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30385,31181)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7353,.truncation 4⟩, ⟨17667,.truncation 2⟩, ⟨19275,.fallback⟩, ⟨27981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12510,.truncation 3⟩, ⟨22824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16487,.truncation 2⟩, ⟨17667,.neighbor⟩, ⟨18467,.truncation 2⟩, ⟨19275,.fallback⟩, ⟨28781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13310,.truncation 3⟩, ⟨22440,.truncation 1⟩, ⟨22824,.neighbor⟩, ⟨23624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18467,.neighbor⟩, ⟨19267,.truncation 2⟩, ⟨19275,.fallback⟩, ⟨29581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22440,.truncation 1⟩, ⟨23624,.neighbor⟩, ⟨24424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24424,.neighbor⟩, ⟨25224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17667,19275)]
  | 1, true => [(18467,19275)]
  | 2, true => [(19267,19275)]
  | _, _ => []

end Stage2001

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2001.overrides,Stage2001.pieces⟩,Stage2001.quadraticRuns⟩,Stage2001.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2001 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5957 (ordinaryHeadBands% 5957,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2000 Rebate800OrdinaryScanReads1999To2000.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2000<headSlot k) (high : headSlot k≤2001) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2001 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2001 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2001=5957 by decide +kernel] at lower
  rw [show firstHeadScore 2001=5957 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5957≤k := lower.trans starts
  have beforeEnd : k<5965 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2000 2001
    Rebate800OrdinaryScanReads1999To2000.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2000To2001

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2001To2002

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2002

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30381,31177)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7333,.truncation 4⟩, ⟨17655,.truncation 2⟩, ⟨19263,.fallback⟩, ⟨27977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12494,.truncation 3⟩, ⟨22816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16475,.truncation 2⟩, ⟨17655,.neighbor⟩, ⟨18455,.truncation 2⟩, ⟨19263,.fallback⟩, ⟨28777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13294,.truncation 3⟩, ⟨22432,.truncation 1⟩, ⟨22816,.neighbor⟩, ⟨23616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18455,.neighbor⟩, ⟨19255,.truncation 2⟩, ⟨19263,.fallback⟩, ⟨29577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22432,.truncation 1⟩, ⟨23616,.neighbor⟩, ⟨24416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24416,.neighbor⟩, ⟨25216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17655,19263)]
  | 1, true => [(18455,19263)]
  | 2, true => [(19255,19263)]
  | _, _ => []

end Stage2002

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2002.overrides,Stage2002.pieces⟩,Stage2002.quadraticRuns⟩,Stage2002.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2002 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5961 (ordinaryHeadBands% 5961,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2001 Rebate800OrdinaryScanReads2000To2001.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2001<headSlot k) (high : headSlot k≤2002) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2002 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2002 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2002=5961 by decide +kernel] at lower
  rw [show firstHeadScore 2002=5961 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5961≤k := lower.trans starts
  have beforeEnd : k<5969 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2001 2002
    Rebate800OrdinaryScanReads2000To2001.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2001To2002

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2002To2003

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2003

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30377,31173)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7313,.truncation 4⟩, ⟨17643,.truncation 2⟩, ⟨19251,.fallback⟩, ⟨27973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12478,.truncation 3⟩, ⟨22808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16463,.truncation 2⟩, ⟨17643,.neighbor⟩, ⟨18443,.truncation 2⟩, ⟨19251,.fallback⟩, ⟨28773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13278,.truncation 3⟩, ⟨22424,.truncation 1⟩, ⟨22808,.neighbor⟩, ⟨23608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18443,.neighbor⟩, ⟨19243,.truncation 2⟩, ⟨19251,.fallback⟩, ⟨29573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22424,.truncation 1⟩, ⟨23608,.neighbor⟩, ⟨24408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24408,.neighbor⟩, ⟨25208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17643,19251)]
  | 1, true => [(18443,19251)]
  | 2, true => [(19243,19251)]
  | _, _ => []

end Stage2003

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2003.overrides,Stage2003.pieces⟩,Stage2003.quadraticRuns⟩,Stage2003.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2003 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5965 (ordinaryHeadBands% 5965,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2002 Rebate800OrdinaryScanReads2001To2002.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2002<headSlot k) (high : headSlot k≤2003) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2003 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2003 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2003=5965 by decide +kernel] at lower
  rw [show firstHeadScore 2003=5965 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5965≤k := lower.trans starts
  have beforeEnd : k<5973 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2002 2003
    Rebate800OrdinaryScanReads2001To2002.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2002To2003

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2003To2004

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2004

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30373,31169)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7293,.truncation 4⟩, ⟨17631,.truncation 2⟩, ⟨19239,.fallback⟩, ⟨27969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12462,.truncation 3⟩, ⟨22800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16451,.truncation 2⟩, ⟨17631,.neighbor⟩, ⟨18431,.truncation 2⟩, ⟨19239,.fallback⟩, ⟨28769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13262,.truncation 3⟩, ⟨22416,.truncation 1⟩, ⟨22800,.neighbor⟩, ⟨23600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18431,.neighbor⟩, ⟨19231,.truncation 2⟩, ⟨19239,.fallback⟩, ⟨29569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22416,.truncation 1⟩, ⟨23600,.neighbor⟩, ⟨24400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24400,.neighbor⟩, ⟨25200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17631,19239)]
  | 1, true => [(18431,19239)]
  | 2, true => [(19231,19239)]
  | _, _ => []

end Stage2004

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2004.overrides,Stage2004.pieces⟩,Stage2004.quadraticRuns⟩,Stage2004.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2004 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5969 (ordinaryHeadBands% 5969,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2003 Rebate800OrdinaryScanReads2002To2003.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2003<headSlot k) (high : headSlot k≤2004) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2004 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2004 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2004=5969 by decide +kernel] at lower
  rw [show firstHeadScore 2004=5969 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5969≤k := lower.trans starts
  have beforeEnd : k<5977 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2003 2004
    Rebate800OrdinaryScanReads2002To2003.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2003To2004

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2004To2005

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2005

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30369,31165)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7273,.truncation 4⟩, ⟨17619,.truncation 2⟩, ⟨19227,.fallback⟩, ⟨27965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12446,.truncation 3⟩, ⟨22792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16439,.truncation 2⟩, ⟨17619,.neighbor⟩, ⟨18419,.truncation 2⟩, ⟨19227,.fallback⟩, ⟨28765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13246,.truncation 3⟩, ⟨22408,.truncation 1⟩, ⟨22792,.neighbor⟩, ⟨23592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18419,.neighbor⟩, ⟨19219,.truncation 2⟩, ⟨19227,.fallback⟩, ⟨29565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22408,.truncation 1⟩, ⟨23592,.neighbor⟩, ⟨24392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24392,.neighbor⟩, ⟨25192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17619,19227)]
  | 1, true => [(18419,19227)]
  | 2, true => [(19219,19227)]
  | _, _ => []

end Stage2005

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2005.overrides,Stage2005.pieces⟩,Stage2005.quadraticRuns⟩,Stage2005.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2005 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5973 (ordinaryHeadBands% 5973,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2004 Rebate800OrdinaryScanReads2003To2004.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2004<headSlot k) (high : headSlot k≤2005) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2005 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2005 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2005=5973 by decide +kernel] at lower
  rw [show firstHeadScore 2005=5973 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5973≤k := lower.trans starts
  have beforeEnd : k<5981 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2004 2005
    Rebate800OrdinaryScanReads2003To2004.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2004To2005

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2005To2006

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2006

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30365,31161)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7253,.truncation 4⟩, ⟨17607,.truncation 2⟩, ⟨19215,.fallback⟩, ⟨27961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12430,.truncation 3⟩, ⟨22784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16427,.truncation 2⟩, ⟨17607,.neighbor⟩, ⟨18407,.truncation 2⟩, ⟨19215,.fallback⟩, ⟨28761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13230,.truncation 3⟩, ⟨22400,.truncation 1⟩, ⟨22784,.neighbor⟩, ⟨23584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18407,.neighbor⟩, ⟨19207,.truncation 2⟩, ⟨19215,.fallback⟩, ⟨29561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22400,.truncation 1⟩, ⟨23584,.neighbor⟩, ⟨24384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24384,.neighbor⟩, ⟨25184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17607,19215)]
  | 1, true => [(18407,19215)]
  | 2, true => [(19207,19215)]
  | _, _ => []

end Stage2006

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2006.overrides,Stage2006.pieces⟩,Stage2006.quadraticRuns⟩,Stage2006.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2006 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5977 (ordinaryHeadBands% 5977,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2005 Rebate800OrdinaryScanReads2004To2005.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2005<headSlot k) (high : headSlot k≤2006) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2006 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2006 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2006=5977 by decide +kernel] at lower
  rw [show firstHeadScore 2006=5977 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5977≤k := lower.trans starts
  have beforeEnd : k<5985 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2005 2006
    Rebate800OrdinaryScanReads2004To2005.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2005To2006

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2006To2007

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2007

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30361,31157)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7233,.truncation 4⟩, ⟨17595,.truncation 2⟩, ⟨19203,.fallback⟩, ⟨27957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12414,.truncation 3⟩, ⟨22776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16415,.truncation 2⟩, ⟨17595,.neighbor⟩, ⟨18395,.truncation 2⟩, ⟨19203,.fallback⟩, ⟨28757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13214,.truncation 3⟩, ⟨22392,.truncation 1⟩, ⟨22776,.neighbor⟩, ⟨23576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18395,.neighbor⟩, ⟨19195,.truncation 2⟩, ⟨19203,.fallback⟩, ⟨29557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22392,.truncation 1⟩, ⟨23576,.neighbor⟩, ⟨24376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24376,.neighbor⟩, ⟨25176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17595,19203)]
  | 1, true => [(18395,19203)]
  | 2, true => [(19195,19203)]
  | _, _ => []

end Stage2007

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2007.overrides,Stage2007.pieces⟩,Stage2007.quadraticRuns⟩,Stage2007.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2007 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5981 (ordinaryHeadBands% 5981,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2006 Rebate800OrdinaryScanReads2005To2006.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2006<headSlot k) (high : headSlot k≤2007) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2007 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2007 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2007=5981 by decide +kernel] at lower
  rw [show firstHeadScore 2007=5981 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5981≤k := lower.trans starts
  have beforeEnd : k<5989 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2006 2007
    Rebate800OrdinaryScanReads2005To2006.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2006To2007

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2007To2008

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2008

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30357,31153)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7213,.truncation 4⟩, ⟨17583,.truncation 2⟩, ⟨19191,.fallback⟩, ⟨27953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12398,.truncation 3⟩, ⟨22768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16403,.truncation 2⟩, ⟨17583,.neighbor⟩, ⟨18383,.truncation 2⟩, ⟨19191,.fallback⟩, ⟨28753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13198,.truncation 3⟩, ⟨22384,.truncation 1⟩, ⟨22768,.neighbor⟩, ⟨23568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18383,.neighbor⟩, ⟨19183,.truncation 2⟩, ⟨19191,.fallback⟩, ⟨29553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22384,.truncation 1⟩, ⟨23568,.neighbor⟩, ⟨24368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24368,.neighbor⟩, ⟨25168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17583,19191)]
  | 1, true => [(18383,19191)]
  | 2, true => [(19183,19191)]
  | _, _ => []

end Stage2008

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2008.overrides,Stage2008.pieces⟩,Stage2008.quadraticRuns⟩,Stage2008.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2008 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5985 (ordinaryHeadBands% 5985,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2007 Rebate800OrdinaryScanReads2006To2007.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2007<headSlot k) (high : headSlot k≤2008) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2008 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2008 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2008=5985 by decide +kernel] at lower
  rw [show firstHeadScore 2008=5985 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5985≤k := lower.trans starts
  have beforeEnd : k<5993 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2007 2008
    Rebate800OrdinaryScanReads2006To2007.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2007To2008

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2008To2009

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2009

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30353,31149)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7193,.truncation 4⟩, ⟨17571,.truncation 2⟩, ⟨19179,.fallback⟩, ⟨27949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12382,.truncation 3⟩, ⟨22760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16391,.truncation 2⟩, ⟨17571,.neighbor⟩, ⟨18371,.truncation 2⟩, ⟨19179,.fallback⟩, ⟨28749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13182,.truncation 3⟩, ⟨22376,.truncation 1⟩, ⟨22760,.neighbor⟩, ⟨23560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18371,.neighbor⟩, ⟨19171,.truncation 2⟩, ⟨19179,.fallback⟩, ⟨29549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22376,.truncation 1⟩, ⟨23560,.neighbor⟩, ⟨24360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24360,.neighbor⟩, ⟨25160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17571,19179)]
  | 1, true => [(18371,19179)]
  | 2, true => [(19171,19179)]
  | _, _ => []

end Stage2009

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2009.overrides,Stage2009.pieces⟩,Stage2009.quadraticRuns⟩,Stage2009.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2009 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5989 (ordinaryHeadBands% 5989,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2008 Rebate800OrdinaryScanReads2007To2008.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2008<headSlot k) (high : headSlot k≤2009) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2009 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2009 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2009=5989 by decide +kernel] at lower
  rw [show firstHeadScore 2009=5989 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5989≤k := lower.trans starts
  have beforeEnd : k<5997 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2008 2009
    Rebate800OrdinaryScanReads2007To2008.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2008To2009

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2009To2010

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2010

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30349,31145)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7173,.truncation 4⟩, ⟨17559,.truncation 2⟩, ⟨19167,.fallback⟩, ⟨27945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12366,.truncation 3⟩, ⟨22752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16379,.truncation 2⟩, ⟨17559,.neighbor⟩, ⟨18359,.truncation 2⟩, ⟨19167,.fallback⟩, ⟨28745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13166,.truncation 3⟩, ⟨22368,.truncation 1⟩, ⟨22752,.neighbor⟩, ⟨23552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18359,.neighbor⟩, ⟨19159,.truncation 2⟩, ⟨19167,.fallback⟩, ⟨29545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22368,.truncation 1⟩, ⟨23552,.neighbor⟩, ⟨24352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24352,.neighbor⟩, ⟨25152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17559,19167)]
  | 1, true => [(18359,19167)]
  | 2, true => [(19159,19167)]
  | _, _ => []

end Stage2010

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2010.overrides,Stage2010.pieces⟩,Stage2010.quadraticRuns⟩,Stage2010.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2010 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5993 (ordinaryHeadBands% 5993,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2009 Rebate800OrdinaryScanReads2008To2009.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2009<headSlot k) (high : headSlot k≤2010) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2010 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2010 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2010=5993 by decide +kernel] at lower
  rw [show firstHeadScore 2010=5993 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5993≤k := lower.trans starts
  have beforeEnd : k<6001 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2009 2010
    Rebate800OrdinaryScanReads2008To2009.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2009To2010

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2010To2011

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2011

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30345,31141)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7153,.truncation 4⟩, ⟨17547,.truncation 2⟩, ⟨19155,.fallback⟩, ⟨27941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12350,.truncation 3⟩, ⟨22744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16367,.truncation 2⟩, ⟨17547,.neighbor⟩, ⟨18347,.truncation 2⟩, ⟨19155,.fallback⟩, ⟨28741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13150,.truncation 3⟩, ⟨22360,.truncation 1⟩, ⟨22744,.neighbor⟩, ⟨23544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18347,.neighbor⟩, ⟨19147,.truncation 2⟩, ⟨19155,.fallback⟩, ⟨29541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22360,.truncation 1⟩, ⟨23544,.neighbor⟩, ⟨24344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24344,.neighbor⟩, ⟨25144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17547,19155)]
  | 1, true => [(18347,19155)]
  | 2, true => [(19147,19155)]
  | _, _ => []

end Stage2011

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2011.overrides,Stage2011.pieces⟩,Stage2011.quadraticRuns⟩,Stage2011.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2011 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5997 (ordinaryHeadBands% 5997,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2010 Rebate800OrdinaryScanReads2009To2010.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2010<headSlot k) (high : headSlot k≤2011) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2011 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2011 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2011=5997 by decide +kernel] at lower
  rw [show firstHeadScore 2011=5997 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5997≤k := lower.trans starts
  have beforeEnd : k<6005 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2010 2011
    Rebate800OrdinaryScanReads2009To2010.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2010To2011

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2011To2012

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2012

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30341,31137)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7133,.truncation 4⟩, ⟨17535,.truncation 2⟩, ⟨19143,.fallback⟩, ⟨27937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12334,.truncation 3⟩, ⟨22736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16355,.truncation 2⟩, ⟨17535,.neighbor⟩, ⟨18335,.truncation 2⟩, ⟨19143,.fallback⟩, ⟨28737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13134,.truncation 3⟩, ⟨22352,.truncation 1⟩, ⟨22736,.neighbor⟩, ⟨23536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18335,.neighbor⟩, ⟨19135,.truncation 2⟩, ⟨19143,.fallback⟩, ⟨29537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22352,.truncation 1⟩, ⟨23536,.neighbor⟩, ⟨24336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24336,.neighbor⟩, ⟨25136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17535,19143)]
  | 1, true => [(18335,19143)]
  | 2, true => [(19135,19143)]
  | _, _ => []

end Stage2012

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2012.overrides,Stage2012.pieces⟩,Stage2012.quadraticRuns⟩,Stage2012.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2012 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6001 (ordinaryHeadBands% 6001,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2011 Rebate800OrdinaryScanReads2010To2011.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2011<headSlot k) (high : headSlot k≤2012) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2012 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2012 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2012=6001 by decide +kernel] at lower
  rw [show firstHeadScore 2012=6001 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6001≤k := lower.trans starts
  have beforeEnd : k<6009 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2011 2012
    Rebate800OrdinaryScanReads2010To2011.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2011To2012

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2012To2013

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2013

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30337,31133)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7113,.truncation 4⟩, ⟨17523,.truncation 2⟩, ⟨19131,.fallback⟩, ⟨27933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12318,.truncation 3⟩, ⟨22728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16343,.truncation 2⟩, ⟨17523,.neighbor⟩, ⟨18323,.truncation 2⟩, ⟨19131,.fallback⟩, ⟨28733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13118,.truncation 3⟩, ⟨22344,.truncation 1⟩, ⟨22728,.neighbor⟩, ⟨23528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18323,.neighbor⟩, ⟨19123,.truncation 2⟩, ⟨19131,.fallback⟩, ⟨29533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22344,.truncation 1⟩, ⟨23528,.neighbor⟩, ⟨24328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24328,.neighbor⟩, ⟨25128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17523,19131)]
  | 1, true => [(18323,19131)]
  | 2, true => [(19123,19131)]
  | _, _ => []

end Stage2013

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2013.overrides,Stage2013.pieces⟩,Stage2013.quadraticRuns⟩,Stage2013.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2013 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6005 (ordinaryHeadBands% 6005,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2012 Rebate800OrdinaryScanReads2011To2012.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2012<headSlot k) (high : headSlot k≤2013) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2013 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2013 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2013=6005 by decide +kernel] at lower
  rw [show firstHeadScore 2013=6005 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6005≤k := lower.trans starts
  have beforeEnd : k<6013 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2012 2013
    Rebate800OrdinaryScanReads2011To2012.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2012To2013

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2013To2014

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2014

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30333,31129)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7093,.truncation 4⟩, ⟨17511,.truncation 2⟩, ⟨19119,.fallback⟩, ⟨27929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12302,.truncation 3⟩, ⟨22720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16331,.truncation 2⟩, ⟨17511,.neighbor⟩, ⟨18311,.truncation 2⟩, ⟨19119,.fallback⟩, ⟨28729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13102,.truncation 3⟩, ⟨22336,.truncation 1⟩, ⟨22720,.neighbor⟩, ⟨23520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18311,.neighbor⟩, ⟨19111,.truncation 2⟩, ⟨19119,.fallback⟩, ⟨29529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22336,.truncation 1⟩, ⟨23520,.neighbor⟩, ⟨24320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24320,.neighbor⟩, ⟨25120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17511,19119)]
  | 1, true => [(18311,19119)]
  | 2, true => [(19111,19119)]
  | _, _ => []

end Stage2014

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2014.overrides,Stage2014.pieces⟩,Stage2014.quadraticRuns⟩,Stage2014.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2014 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6009 (ordinaryHeadBands% 6009,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2013 Rebate800OrdinaryScanReads2012To2013.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2013<headSlot k) (high : headSlot k≤2014) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2014 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2014 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2014=6009 by decide +kernel] at lower
  rw [show firstHeadScore 2014=6009 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6009≤k := lower.trans starts
  have beforeEnd : k<6017 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2013 2014
    Rebate800OrdinaryScanReads2012To2013.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2013To2014

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2014To2015

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2015

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30329,31125)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7073,.truncation 4⟩, ⟨17499,.truncation 2⟩, ⟨19107,.fallback⟩, ⟨27925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12286,.truncation 3⟩, ⟨22712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16319,.truncation 2⟩, ⟨17499,.neighbor⟩, ⟨18299,.truncation 2⟩, ⟨19107,.fallback⟩, ⟨28725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13086,.truncation 3⟩, ⟨22328,.truncation 1⟩, ⟨22712,.neighbor⟩, ⟨23512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18299,.neighbor⟩, ⟨19099,.truncation 2⟩, ⟨19107,.fallback⟩, ⟨29525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22328,.truncation 1⟩, ⟨23512,.neighbor⟩, ⟨24312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24312,.neighbor⟩, ⟨25112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17499,19107)]
  | 1, true => [(18299,19107)]
  | 2, true => [(19099,19107)]
  | _, _ => []

end Stage2015

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2015.overrides,Stage2015.pieces⟩,Stage2015.quadraticRuns⟩,Stage2015.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2015 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6013 (ordinaryHeadBands% 6013,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2014 Rebate800OrdinaryScanReads2013To2014.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2014<headSlot k) (high : headSlot k≤2015) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2015 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2015 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2015=6013 by decide +kernel] at lower
  rw [show firstHeadScore 2015=6013 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6013≤k := lower.trans starts
  have beforeEnd : k<6021 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2014 2015
    Rebate800OrdinaryScanReads2013To2014.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2014To2015

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2015To2016

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2016

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30325,31121)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7053,.truncation 4⟩, ⟨17487,.truncation 2⟩, ⟨19095,.fallback⟩, ⟨27921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12270,.truncation 3⟩, ⟨22704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16307,.truncation 2⟩, ⟨17487,.neighbor⟩, ⟨18287,.truncation 2⟩, ⟨19095,.fallback⟩, ⟨28721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13070,.truncation 3⟩, ⟨22320,.truncation 1⟩, ⟨22704,.neighbor⟩, ⟨23504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18287,.neighbor⟩, ⟨19087,.truncation 2⟩, ⟨19095,.fallback⟩, ⟨29521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22320,.truncation 1⟩, ⟨23504,.neighbor⟩, ⟨24304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24304,.neighbor⟩, ⟨25104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17487,19095)]
  | 1, true => [(18287,19095)]
  | 2, true => [(19087,19095)]
  | _, _ => []

end Stage2016

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2016.overrides,Stage2016.pieces⟩,Stage2016.quadraticRuns⟩,Stage2016.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2016 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6017 (ordinaryHeadBands% 6017,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2015 Rebate800OrdinaryScanReads2014To2015.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2015<headSlot k) (high : headSlot k≤2016) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2016 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2016 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2016=6017 by decide +kernel] at lower
  rw [show firstHeadScore 2016=6017 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6017≤k := lower.trans starts
  have beforeEnd : k<6025 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2015 2016
    Rebate800OrdinaryScanReads2014To2015.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2015To2016

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2016To2017

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2017

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30321,31117)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7033,.truncation 4⟩, ⟨17475,.truncation 2⟩, ⟨19083,.fallback⟩, ⟨27917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12254,.truncation 3⟩, ⟨22696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16295,.truncation 2⟩, ⟨17475,.neighbor⟩, ⟨18275,.truncation 2⟩, ⟨19083,.fallback⟩, ⟨28717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13054,.truncation 3⟩, ⟨22312,.truncation 1⟩, ⟨22696,.neighbor⟩, ⟨23496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18275,.neighbor⟩, ⟨19075,.truncation 2⟩, ⟨19083,.fallback⟩, ⟨29517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22312,.truncation 1⟩, ⟨23496,.neighbor⟩, ⟨24296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24296,.neighbor⟩, ⟨25096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17475,19083)]
  | 1, true => [(18275,19083)]
  | 2, true => [(19075,19083)]
  | _, _ => []

end Stage2017

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2017.overrides,Stage2017.pieces⟩,Stage2017.quadraticRuns⟩,Stage2017.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2017 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6021 (ordinaryHeadBands% 6021,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2016 Rebate800OrdinaryScanReads2015To2016.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2016<headSlot k) (high : headSlot k≤2017) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2017 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2017 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2017=6021 by decide +kernel] at lower
  rw [show firstHeadScore 2017=6021 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6021≤k := lower.trans starts
  have beforeEnd : k<6029 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2016 2017
    Rebate800OrdinaryScanReads2015To2016.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2016To2017

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2017To2018

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2018

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30317,31113)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨7013,.truncation 4⟩, ⟨17463,.truncation 2⟩, ⟨19071,.fallback⟩, ⟨27913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12238,.truncation 3⟩, ⟨22688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16283,.truncation 2⟩, ⟨17463,.neighbor⟩, ⟨18263,.truncation 2⟩, ⟨19071,.fallback⟩, ⟨28713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13038,.truncation 3⟩, ⟨22304,.truncation 1⟩, ⟨22688,.neighbor⟩, ⟨23488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18263,.neighbor⟩, ⟨19063,.truncation 2⟩, ⟨19071,.fallback⟩, ⟨29513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22304,.truncation 1⟩, ⟨23488,.neighbor⟩, ⟨24288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24288,.neighbor⟩, ⟨25088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17463,19071)]
  | 1, true => [(18263,19071)]
  | 2, true => [(19063,19071)]
  | _, _ => []

end Stage2018

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2018.overrides,Stage2018.pieces⟩,Stage2018.quadraticRuns⟩,Stage2018.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2018 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6025 (ordinaryHeadBands% 6025,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2017 Rebate800OrdinaryScanReads2016To2017.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2017<headSlot k) (high : headSlot k≤2018) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2018 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2018 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2018=6025 by decide +kernel] at lower
  rw [show firstHeadScore 2018=6025 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6025≤k := lower.trans starts
  have beforeEnd : k<6033 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2017 2018
    Rebate800OrdinaryScanReads2016To2017.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2017To2018

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2018To2019

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2019

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30313,31109)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6993,.truncation 4⟩, ⟨17451,.truncation 2⟩, ⟨19059,.fallback⟩, ⟨27909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12222,.truncation 3⟩, ⟨22680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16271,.truncation 2⟩, ⟨17451,.neighbor⟩, ⟨18251,.truncation 2⟩, ⟨19059,.fallback⟩, ⟨28709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13022,.truncation 3⟩, ⟨22296,.truncation 1⟩, ⟨22680,.neighbor⟩, ⟨23480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18251,.neighbor⟩, ⟨19051,.truncation 2⟩, ⟨19059,.fallback⟩, ⟨29509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22296,.truncation 1⟩, ⟨23480,.neighbor⟩, ⟨24280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24280,.neighbor⟩, ⟨25080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17451,19059)]
  | 1, true => [(18251,19059)]
  | 2, true => [(19051,19059)]
  | _, _ => []

end Stage2019

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2019.overrides,Stage2019.pieces⟩,Stage2019.quadraticRuns⟩,Stage2019.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2019 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6029 (ordinaryHeadBands% 6029,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2018 Rebate800OrdinaryScanReads2017To2018.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2018<headSlot k) (high : headSlot k≤2019) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2019 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2019 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2019=6029 by decide +kernel] at lower
  rw [show firstHeadScore 2019=6029 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6029≤k := lower.trans starts
  have beforeEnd : k<6037 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2018 2019
    Rebate800OrdinaryScanReads2017To2018.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2018To2019

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2019To2020

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2020

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30309,31105)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6973,.truncation 4⟩, ⟨17439,.truncation 2⟩, ⟨19047,.fallback⟩, ⟨27905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12206,.truncation 3⟩, ⟨22672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16259,.truncation 2⟩, ⟨17439,.neighbor⟩, ⟨18239,.truncation 2⟩, ⟨19047,.fallback⟩, ⟨28705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13006,.truncation 3⟩, ⟨22288,.truncation 1⟩, ⟨22672,.neighbor⟩, ⟨23472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18239,.neighbor⟩, ⟨19039,.truncation 2⟩, ⟨19047,.fallback⟩, ⟨29505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22288,.truncation 1⟩, ⟨23472,.neighbor⟩, ⟨24272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24272,.neighbor⟩, ⟨25072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17439,19047)]
  | 1, true => [(18239,19047)]
  | 2, true => [(19039,19047)]
  | _, _ => []

end Stage2020

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2020.overrides,Stage2020.pieces⟩,Stage2020.quadraticRuns⟩,Stage2020.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2020 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6033 (ordinaryHeadBands% 6033,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2019 Rebate800OrdinaryScanReads2018To2019.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2019<headSlot k) (high : headSlot k≤2020) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2020 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2020 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2020=6033 by decide +kernel] at lower
  rw [show firstHeadScore 2020=6033 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6033≤k := lower.trans starts
  have beforeEnd : k<6041 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2019 2020
    Rebate800OrdinaryScanReads2018To2019.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2019To2020

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2020To2021

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2021

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30305,31101)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6953,.truncation 4⟩, ⟨17427,.truncation 2⟩, ⟨19035,.fallback⟩, ⟨27901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12190,.truncation 3⟩, ⟨22664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16247,.truncation 2⟩, ⟨17427,.neighbor⟩, ⟨18227,.truncation 2⟩, ⟨19035,.fallback⟩, ⟨28701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12990,.truncation 3⟩, ⟨22280,.truncation 1⟩, ⟨22664,.neighbor⟩, ⟨23464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18227,.neighbor⟩, ⟨19027,.truncation 2⟩, ⟨19035,.fallback⟩, ⟨29501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22280,.truncation 1⟩, ⟨23464,.neighbor⟩, ⟨24264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24264,.neighbor⟩, ⟨25064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17427,19035)]
  | 1, true => [(18227,19035)]
  | 2, true => [(19027,19035)]
  | _, _ => []

end Stage2021

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2021.overrides,Stage2021.pieces⟩,Stage2021.quadraticRuns⟩,Stage2021.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2021 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6037 (ordinaryHeadBands% 6037,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2020 Rebate800OrdinaryScanReads2019To2020.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2020<headSlot k) (high : headSlot k≤2021) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2021 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2021 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2021=6037 by decide +kernel] at lower
  rw [show firstHeadScore 2021=6037 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6037≤k := lower.trans starts
  have beforeEnd : k<6045 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2020 2021
    Rebate800OrdinaryScanReads2019To2020.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2020To2021

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2021To2022

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2022

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30301,31097)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6933,.truncation 4⟩, ⟨17415,.truncation 2⟩, ⟨19023,.fallback⟩, ⟨27897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12174,.truncation 3⟩, ⟨22656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16235,.truncation 2⟩, ⟨17415,.neighbor⟩, ⟨18215,.truncation 2⟩, ⟨19023,.fallback⟩, ⟨28697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12974,.truncation 3⟩, ⟨22272,.truncation 1⟩, ⟨22656,.neighbor⟩, ⟨23456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18215,.neighbor⟩, ⟨19015,.truncation 2⟩, ⟨19023,.fallback⟩, ⟨29497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22272,.truncation 1⟩, ⟨23456,.neighbor⟩, ⟨24256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24256,.neighbor⟩, ⟨25056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17415,19023)]
  | 1, true => [(18215,19023)]
  | 2, true => [(19015,19023)]
  | _, _ => []

end Stage2022

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2022.overrides,Stage2022.pieces⟩,Stage2022.quadraticRuns⟩,Stage2022.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2022 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6041 (ordinaryHeadBands% 6041,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2021 Rebate800OrdinaryScanReads2020To2021.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2021<headSlot k) (high : headSlot k≤2022) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2022 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2022 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2022=6041 by decide +kernel] at lower
  rw [show firstHeadScore 2022=6041 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6041≤k := lower.trans starts
  have beforeEnd : k<6049 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2021 2022
    Rebate800OrdinaryScanReads2020To2021.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2021To2022

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2022To2023

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2023

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30297,31093)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6913,.truncation 4⟩, ⟨17403,.truncation 2⟩, ⟨19011,.fallback⟩, ⟨27893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12158,.truncation 3⟩, ⟨22648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16223,.truncation 2⟩, ⟨17403,.neighbor⟩, ⟨18203,.truncation 2⟩, ⟨19011,.fallback⟩, ⟨28693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12958,.truncation 3⟩, ⟨22264,.truncation 1⟩, ⟨22648,.neighbor⟩, ⟨23448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18203,.neighbor⟩, ⟨19003,.truncation 2⟩, ⟨19011,.fallback⟩, ⟨29493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22264,.truncation 1⟩, ⟨23448,.neighbor⟩, ⟨24248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24248,.neighbor⟩, ⟨25048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17403,19011)]
  | 1, true => [(18203,19011)]
  | 2, true => [(19003,19011)]
  | _, _ => []

end Stage2023

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2023.overrides,Stage2023.pieces⟩,Stage2023.quadraticRuns⟩,Stage2023.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2023 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6045 (ordinaryHeadBands% 6045,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2022 Rebate800OrdinaryScanReads2021To2022.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2022<headSlot k) (high : headSlot k≤2023) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2023 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2023 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2023=6045 by decide +kernel] at lower
  rw [show firstHeadScore 2023=6045 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6045≤k := lower.trans starts
  have beforeEnd : k<6053 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2022 2023
    Rebate800OrdinaryScanReads2021To2022.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2022To2023

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2023To2024

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2024

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30293,31089)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6893,.truncation 4⟩, ⟨17391,.truncation 2⟩, ⟨18999,.fallback⟩, ⟨27889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12142,.truncation 3⟩, ⟨22640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16211,.truncation 2⟩, ⟨17391,.neighbor⟩, ⟨18191,.truncation 2⟩, ⟨18999,.fallback⟩, ⟨28689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12942,.truncation 3⟩, ⟨22256,.truncation 1⟩, ⟨22640,.neighbor⟩, ⟨23440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18191,.neighbor⟩, ⟨18991,.truncation 2⟩, ⟨18999,.fallback⟩, ⟨29489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22256,.truncation 1⟩, ⟨23440,.neighbor⟩, ⟨24240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24240,.neighbor⟩, ⟨25040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17391,18999)]
  | 1, true => [(18191,18999)]
  | 2, true => [(18991,18999)]
  | _, _ => []

end Stage2024

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2024.overrides,Stage2024.pieces⟩,Stage2024.quadraticRuns⟩,Stage2024.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2024.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6049 (ordinaryHeadBands% 6049,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2023 Rebate800OrdinaryScanReads2022To2023.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2023<headSlot k) (high : headSlot k≤2024) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2024 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2024 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2024=6049 by decide +kernel] at lower
  rw [show firstHeadScore 2024=6049 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6049≤k := lower.trans starts
  have beforeEnd : k<6057 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2023 2024
    Rebate800OrdinaryScanReads2022To2023.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2023To2024

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1992To2024

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1992 2024 Rebate800OrdinaryBoundary1992.packed Rebate800OrdinaryBoundary2024.packed :=
  (((((((((((((((((((((((((((((((Rebate800OrdinaryScanReads1992To1993.block).append Rebate800OrdinaryScanReads1993To1994.block).append Rebate800OrdinaryScanReads1994To1995.block).append Rebate800OrdinaryScanReads1995To1996.block).append Rebate800OrdinaryScanReads1996To1997.block).append Rebate800OrdinaryScanReads1997To1998.block).append Rebate800OrdinaryScanReads1998To1999.block).append Rebate800OrdinaryScanReads1999To2000.block).append Rebate800OrdinaryScanReads2000To2001.block).append Rebate800OrdinaryScanReads2001To2002.block).append Rebate800OrdinaryScanReads2002To2003.block).append Rebate800OrdinaryScanReads2003To2004.block).append Rebate800OrdinaryScanReads2004To2005.block).append Rebate800OrdinaryScanReads2005To2006.block).append Rebate800OrdinaryScanReads2006To2007.block).append Rebate800OrdinaryScanReads2007To2008.block).append Rebate800OrdinaryScanReads2008To2009.block).append Rebate800OrdinaryScanReads2009To2010.block).append Rebate800OrdinaryScanReads2010To2011.block).append Rebate800OrdinaryScanReads2011To2012.block).append Rebate800OrdinaryScanReads2012To2013.block).append Rebate800OrdinaryScanReads2013To2014.block).append Rebate800OrdinaryScanReads2014To2015.block).append Rebate800OrdinaryScanReads2015To2016.block).append Rebate800OrdinaryScanReads2016To2017.block).append Rebate800OrdinaryScanReads2017To2018.block).append Rebate800OrdinaryScanReads2018To2019.block).append Rebate800OrdinaryScanReads2019To2020.block).append Rebate800OrdinaryScanReads2020To2021.block).append Rebate800OrdinaryScanReads2021To2022.block).append Rebate800OrdinaryScanReads2022To2023.block).append Rebate800OrdinaryScanReads2023To2024.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1992To2024
