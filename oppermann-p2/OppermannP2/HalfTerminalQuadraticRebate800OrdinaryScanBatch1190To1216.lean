import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1190
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1216

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1190To1192

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1191

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21130,.truncation 4⟩, ⟨26807,.truncation 2⟩, ⟨31147,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24016,.truncation 3⟩, ⟨29156,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21111,.truncation 4⟩, ⟨25978,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31947,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23837,.truncation 3⟩, ⟨23838,.neighbor⟩, ⟨23840,.truncation 3⟩, ⟨24016,.neighbor⟩, ⟨28768,.truncation 1⟩, ⟨29156,.neighbor⟩, ⟨29598,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21093,.truncation 4⟩, ⟨25978,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32747,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23830,.truncation 3⟩, ⟨23833,.neighbor⟩, ⟨23834,.truncation 3⟩, ⟨24016,.neighbor⟩, ⟨28768,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21074,.truncation 4⟩, ⟨25978,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33547,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23762,.truncation 3⟩, ⟨23765,.neighbor⟩, ⟨23767,.truncation 3⟩, ⟨24016,.neighbor⟩, ⟨28768,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1191

namespace Stage1192

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21136,.truncation 4⟩, ⟨26805,.truncation 2⟩, ⟨31146,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24013,.truncation 3⟩, ⟨29154,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21120,.truncation 4⟩, ⟨25975,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31946,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23832,.truncation 3⟩, ⟨23833,.neighbor⟩, ⟨23834,.truncation 3⟩, ⟨23835,.neighbor⟩, ⟨23837,.truncation 3⟩, ⟨24013,.neighbor⟩, ⟨28765,.truncation 1⟩, ⟨29154,.neighbor⟩, ⟨29596,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21103,.truncation 4⟩, ⟨25975,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32746,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23829,.truncation 3⟩, ⟨24013,.neighbor⟩, ⟨28765,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21086,.truncation 4⟩, ⟨25975,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33546,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23758,.truncation 3⟩, ⟨23759,.neighbor⟩, ⟨23760,.truncation 3⟩, ⟨23761,.neighbor⟩, ⟨23762,.truncation 3⟩, ⟨23766,.neighbor⟩, ⟨23767,.truncation 3⟩, ⟨24013,.neighbor⟩, ⟨28765,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1192

private def plans : List Plan := [⟨Stage1191.overrides,Stage1191.pieces⟩, ⟨Stage1192.overrides,Stage1192.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1192 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2791 (ordinaryHeadBands% 2791,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1190 Rebate800OrdinaryBoundary1190.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1190<headSlot k) (high : headSlot k≤1192) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1191 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1192 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1191=2791 by decide +kernel] at lower
  rw [show firstHeadScore 1192=2792 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2791≤k := lower.trans starts
  have beforeEnd : k<2800 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1190 1192
    Rebate800OrdinaryBoundary1190.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1190To1192

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1192To1194

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1193

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21130,.truncation 4⟩, ⟨26803,.truncation 2⟩, ⟨31145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24010,.truncation 3⟩, ⟨29152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21112,.truncation 4⟩, ⟨25972,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23829,.truncation 3⟩, ⟨24010,.neighbor⟩, ⟨28763,.truncation 1⟩, ⟨29152,.neighbor⟩, ⟨29595,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21095,.truncation 4⟩, ⟨25972,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23826,.truncation 3⟩, ⟨23827,.neighbor⟩, ⟨23828,.truncation 3⟩, ⟨24010,.neighbor⟩, ⟨28763,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21079,.truncation 4⟩, ⟨25971,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23751,.truncation 3⟩, ⟨23752,.neighbor⟩, ⟨23754,.truncation 3⟩, ⟨23757,.neighbor⟩, ⟨23758,.truncation 3⟩, ⟨23759,.neighbor⟩, ⟨23760,.truncation 3⟩, ⟨23761,.neighbor⟩, ⟨23762,.truncation 3⟩, ⟨24010,.neighbor⟩, ⟨28763,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1193

namespace Stage1194

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21121,.truncation 4⟩, ⟨26800,.truncation 2⟩, ⟨31144,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24007,.truncation 3⟩, ⟨29150,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21103,.truncation 4⟩, ⟨25968,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31944,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23829,.truncation 3⟩, ⟨24007,.neighbor⟩, ⟨28761,.truncation 1⟩, ⟨29150,.neighbor⟩, ⟨29594,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21085,.truncation 4⟩, ⟨25968,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32744,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23820,.truncation 3⟩, ⟨23822,.neighbor⟩, ⟨23823,.truncation 3⟩, ⟨23825,.neighbor⟩, ⟨23826,.truncation 3⟩, ⟨24007,.neighbor⟩, ⟨28761,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21068,.truncation 4⟩, ⟨25968,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33544,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23750,.truncation 3⟩, ⟨23753,.neighbor⟩, ⟨23754,.truncation 3⟩, ⟨23757,.neighbor⟩, ⟨23758,.truncation 3⟩, ⟨24007,.neighbor⟩, ⟨28761,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1194

private def plans : List Plan := [⟨Stage1193.overrides,Stage1193.pieces⟩, ⟨Stage1194.overrides,Stage1194.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1194 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2793 (ordinaryHeadBands% 2793,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1192 Rebate800OrdinaryScanReads1190To1192.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1192<headSlot k) (high : headSlot k≤1194) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1193 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1194 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1193=2793 by decide +kernel] at lower
  rw [show firstHeadScore 1194=2794 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2793≤k := lower.trans starts
  have beforeEnd : k<2802 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1192 1194
    Rebate800OrdinaryScanReads1190To1192.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1192To1194

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1194To1196

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1195

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21121,.truncation 4⟩, ⟨26798,.truncation 2⟩, ⟨31143,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24003,.truncation 3⟩, ⟨29148,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21103,.truncation 4⟩, ⟨25965,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31943,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23820,.truncation 3⟩, ⟨23821,.neighbor⟩, ⟨23824,.truncation 3⟩, ⟨23825,.neighbor⟩, ⟨23826,.truncation 3⟩, ⟨23827,.neighbor⟩, ⟨23828,.truncation 3⟩, ⟨24003,.neighbor⟩, ⟨28759,.truncation 1⟩, ⟨29148,.neighbor⟩, ⟨29592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21087,.truncation 4⟩, ⟨25965,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32743,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23819,.truncation 3⟩, ⟨23825,.neighbor⟩, ⟨23826,.truncation 3⟩, ⟨24003,.neighbor⟩, ⟨28759,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21070,.truncation 4⟩, ⟨25965,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33543,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23746,.truncation 3⟩, ⟨23747,.neighbor⟩, ⟨23748,.truncation 3⟩, ⟨23749,.neighbor⟩, ⟨23750,.truncation 3⟩, ⟨24003,.neighbor⟩, ⟨28759,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1195

namespace Stage1196

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21108,.truncation 4⟩, ⟨26796,.truncation 2⟩, ⟨31142,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24000,.truncation 3⟩, ⟨29146,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21089,.truncation 4⟩, ⟨25962,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31942,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23820,.truncation 3⟩, ⟨23822,.neighbor⟩, ⟨23823,.truncation 3⟩, ⟨23825,.neighbor⟩, ⟨23826,.truncation 3⟩, ⟨24000,.neighbor⟩, ⟨28757,.truncation 1⟩, ⟨29146,.neighbor⟩, ⟨29591,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21071,.truncation 4⟩, ⟨25962,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32742,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23814,.truncation 3⟩, ⟨23816,.neighbor⟩, ⟨23818,.truncation 3⟩, ⟨24000,.neighbor⟩, ⟨28757,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21052,.truncation 4⟩, ⟨25962,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33542,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23746,.truncation 3⟩, ⟨23747,.neighbor⟩, ⟨23748,.truncation 3⟩, ⟨24000,.neighbor⟩, ⟨28757,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1196

private def plans : List Plan := [⟨Stage1195.overrides,Stage1195.pieces⟩, ⟨Stage1196.overrides,Stage1196.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1196 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2795 (ordinaryHeadBands% 2795,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1194 Rebate800OrdinaryScanReads1192To1194.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1194<headSlot k) (high : headSlot k≤1196) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1195 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1196 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1195=2795 by decide +kernel] at lower
  rw [show firstHeadScore 1196=2796 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2795≤k := lower.trans starts
  have beforeEnd : k<2804 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1194 1196
    Rebate800OrdinaryScanReads1192To1194.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1194To1196

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1196To1198

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1197

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21107,.truncation 4⟩, ⟨26794,.truncation 2⟩, ⟨31141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23997,.truncation 3⟩, ⟨29144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21089,.truncation 4⟩, ⟨25960,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23819,.truncation 3⟩, ⟨23825,.neighbor⟩, ⟨23826,.truncation 3⟩, ⟨23997,.neighbor⟩, ⟨28756,.truncation 1⟩, ⟨29144,.neighbor⟩, ⟨29590,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21071,.truncation 4⟩, ⟨25960,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23808,.truncation 3⟩, ⟨23809,.neighbor⟩, ⟨23811,.truncation 3⟩, ⟨23812,.neighbor⟩, ⟨23814,.truncation 3⟩, ⟨23997,.neighbor⟩, ⟨28756,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21053,.truncation 4⟩, ⟨25960,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23743,.truncation 3⟩, ⟨23744,.neighbor⟩, ⟨23746,.truncation 3⟩, ⟨23997,.neighbor⟩, ⟨28756,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1197

namespace Stage1198

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21105,.truncation 4⟩, ⟨26791,.truncation 2⟩, ⟨31140,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23994,.truncation 3⟩, ⟨29142,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21088,.truncation 4⟩, ⟨25957,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31940,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23814,.truncation 3⟩, ⟨23816,.neighbor⟩, ⟨23818,.truncation 3⟩, ⟨23993,.neighbor⟩, ⟨28753,.truncation 1⟩, ⟨29142,.neighbor⟩, ⟨29589,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21070,.truncation 4⟩, ⟨25957,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32740,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23806,.truncation 3⟩, ⟨23807,.neighbor⟩, ⟨23808,.truncation 3⟩, ⟨23810,.neighbor⟩, ⟨23811,.truncation 3⟩, ⟨23813,.neighbor⟩, ⟨23814,.truncation 3⟩, ⟨23993,.neighbor⟩, ⟨28753,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21053,.truncation 4⟩, ⟨25957,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33540,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23736,.truncation 3⟩, ⟨23737,.neighbor⟩, ⟨23742,.truncation 3⟩, ⟨23993,.neighbor⟩, ⟨28753,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1198

private def plans : List Plan := [⟨Stage1197.overrides,Stage1197.pieces⟩, ⟨Stage1198.overrides,Stage1198.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1198 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2797 (ordinaryHeadBands% 2797,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1196 Rebate800OrdinaryScanReads1194To1196.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1196<headSlot k) (high : headSlot k≤1198) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1197 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1198 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1197=2797 by decide +kernel] at lower
  rw [show firstHeadScore 1198=2798 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2797≤k := lower.trans starts
  have beforeEnd : k<2806 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1196 1198
    Rebate800OrdinaryScanReads1194To1196.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1196To1198

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1198To1200

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1199

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21106,.truncation 4⟩, ⟨26789,.truncation 2⟩, ⟨31139,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23990,.truncation 3⟩, ⟨29140,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21089,.truncation 4⟩, ⟨25953,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31939,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23808,.truncation 3⟩, ⟨23809,.neighbor⟩, ⟨23811,.truncation 3⟩, ⟨23812,.neighbor⟩, ⟨23814,.truncation 3⟩, ⟨23990,.neighbor⟩, ⟨28751,.truncation 1⟩, ⟨29140,.neighbor⟩, ⟨29587,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21073,.truncation 4⟩, ⟨25953,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32739,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23800,.truncation 3⟩, ⟨23801,.neighbor⟩, ⟨23805,.truncation 3⟩, ⟨23990,.neighbor⟩, ⟨28751,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21056,.truncation 4⟩, ⟨25953,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33539,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23736,.truncation 3⟩, ⟨23737,.neighbor⟩, ⟨23739,.truncation 3⟩, ⟨23740,.neighbor⟩, ⟨23742,.truncation 3⟩, ⟨23990,.neighbor⟩, ⟨28751,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1199

namespace Stage1200

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21094,.truncation 4⟩, ⟨26787,.truncation 2⟩, ⟨31138,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23987,.truncation 3⟩, ⟨29138,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21075,.truncation 4⟩, ⟨25950,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31938,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23806,.truncation 3⟩, ⟨23807,.neighbor⟩, ⟨23808,.truncation 3⟩, ⟨23813,.neighbor⟩, ⟨23814,.truncation 3⟩, ⟨23987,.neighbor⟩, ⟨28749,.truncation 1⟩, ⟨29138,.neighbor⟩, ⟨29586,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21057,.truncation 4⟩, ⟨25950,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32738,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23800,.truncation 3⟩, ⟨23801,.neighbor⟩, ⟨23803,.truncation 3⟩, ⟨23804,.neighbor⟩, ⟨23805,.truncation 3⟩, ⟨23987,.neighbor⟩, ⟨28749,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21040,.truncation 4⟩, ⟨25950,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33538,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23736,.truncation 3⟩, ⟨23740,.neighbor⟩, ⟨23741,.truncation 3⟩, ⟨23987,.neighbor⟩, ⟨28749,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1200

private def plans : List Plan := [⟨Stage1199.overrides,Stage1199.pieces⟩, ⟨Stage1200.overrides,Stage1200.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1200 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2799 (ordinaryHeadBands% 2799,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1198 Rebate800OrdinaryScanReads1196To1198.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1198<headSlot k) (high : headSlot k≤1200) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1199 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1200 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1199=2799 by decide +kernel] at lower
  rw [show firstHeadScore 1200=2800 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2799≤k := lower.trans starts
  have beforeEnd : k<2808 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1198 1200
    Rebate800OrdinaryScanReads1196To1198.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1198To1200

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1200To1202

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1201

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21088,.truncation 4⟩, ⟨26784,.truncation 2⟩, ⟨31137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23984,.truncation 3⟩, ⟨29136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21069,.truncation 4⟩, ⟨25948,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23800,.truncation 3⟩, ⟨23801,.neighbor⟩, ⟨23805,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨28747,.truncation 1⟩, ⟨29136,.neighbor⟩, ⟨29585,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21051,.truncation 4⟩, ⟨25948,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23799,.truncation 3⟩, ⟨23801,.neighbor⟩, ⟨23802,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨28747,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21033,.truncation 4⟩, ⟨25947,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23731,.truncation 3⟩, ⟨23732,.neighbor⟩, ⟨23734,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨28747,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1201

namespace Stage1202

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21087,.truncation 4⟩, ⟨26782,.truncation 2⟩, ⟨31136,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23980,.truncation 3⟩, ⟨29134,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21068,.truncation 4⟩, ⟨25945,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31936,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23800,.truncation 3⟩, ⟨23801,.neighbor⟩, ⟨23803,.truncation 3⟩, ⟨23804,.neighbor⟩, ⟨23805,.truncation 3⟩, ⟨23980,.neighbor⟩, ⟨28745,.truncation 1⟩, ⟨29134,.neighbor⟩, ⟨29584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21051,.truncation 4⟩, ⟨25945,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32736,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23794,.truncation 3⟩, ⟨23795,.neighbor⟩, ⟨23796,.truncation 3⟩, ⟨23980,.neighbor⟩, ⟨28745,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21033,.truncation 4⟩, ⟨25945,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33536,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23728,.truncation 3⟩, ⟨23729,.neighbor⟩, ⟨23731,.truncation 3⟩, ⟨23733,.neighbor⟩, ⟨23734,.truncation 3⟩, ⟨23980,.neighbor⟩, ⟨28745,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1202

private def plans : List Plan := [⟨Stage1201.overrides,Stage1201.pieces⟩, ⟨Stage1202.overrides,Stage1202.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1202 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2801 (ordinaryHeadBands% 2801,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1200 Rebate800OrdinaryScanReads1198To1200.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1200<headSlot k) (high : headSlot k≤1202) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1201 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1202 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1201=2801 by decide +kernel] at lower
  rw [show firstHeadScore 1202=2802 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2801≤k := lower.trans starts
  have beforeEnd : k<2810 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1200 1202
    Rebate800OrdinaryScanReads1198To1200.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1200To1202

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1202To1204

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1203

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21082,.truncation 4⟩, ⟨26780,.truncation 2⟩, ⟨31135,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23977,.truncation 3⟩, ⟨29132,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21064,.truncation 4⟩, ⟨25942,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31935,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23799,.truncation 3⟩, ⟨23801,.neighbor⟩, ⟨23802,.truncation 3⟩, ⟨23977,.neighbor⟩, ⟨28743,.truncation 1⟩, ⟨29132,.neighbor⟩, ⟨29582,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21046,.truncation 4⟩, ⟨25942,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32735,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23793,.truncation 3⟩, ⟨23795,.neighbor⟩, ⟨23796,.truncation 3⟩, ⟨23977,.neighbor⟩, ⟨28743,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21029,.truncation 4⟩, ⟨25942,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33535,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23723,.truncation 3⟩, ⟨23725,.neighbor⟩, ⟨23728,.truncation 3⟩, ⟨23977,.neighbor⟩, ⟨28743,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1203

namespace Stage1204

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21082,.truncation 4⟩, ⟨26778,.truncation 2⟩, ⟨31134,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23974,.truncation 3⟩, ⟨29130,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21064,.truncation 4⟩, ⟨25938,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31934,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23794,.truncation 3⟩, ⟨23795,.neighbor⟩, ⟨23796,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨28741,.truncation 1⟩, ⟨29130,.neighbor⟩, ⟨29581,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21048,.truncation 4⟩, ⟨25938,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32734,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23790,.truncation 3⟩, ⟨23791,.neighbor⟩, ⟨23792,.truncation 3⟩, ⟨23795,.neighbor⟩, ⟨23796,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨28741,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21031,.truncation 4⟩, ⟨25938,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33534,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23723,.truncation 3⟩, ⟨23725,.neighbor⟩, ⟨23728,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨28741,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1204

private def plans : List Plan := [⟨Stage1203.overrides,Stage1203.pieces⟩, ⟨Stage1204.overrides,Stage1204.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1204 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2803 (ordinaryHeadBands% 2803,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1202 Rebate800OrdinaryScanReads1200To1202.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1202<headSlot k) (high : headSlot k≤1204) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1203 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1204 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1203=2803 by decide +kernel] at lower
  rw [show firstHeadScore 1204=2804 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2803≤k := lower.trans starts
  have beforeEnd : k<2812 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1202 1204
    Rebate800OrdinaryScanReads1200To1202.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1202To1204

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1204To1206

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1205

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21076,.truncation 4⟩, ⟨26775,.truncation 2⟩, ⟨31133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23970,.truncation 3⟩, ⟨29128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21059,.truncation 4⟩, ⟨25935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23793,.truncation 3⟩, ⟨23795,.neighbor⟩, ⟨23796,.truncation 3⟩, ⟨23970,.neighbor⟩, ⟨28739,.truncation 1⟩, ⟨29128,.neighbor⟩, ⟨29580,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21041,.truncation 4⟩, ⟨25935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23788,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨23970,.neighbor⟩, ⟨28739,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21024,.truncation 4⟩, ⟨25935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23722,.truncation 3⟩, ⟨23725,.neighbor⟩, ⟨23726,.truncation 3⟩, ⟨23970,.neighbor⟩, ⟨28739,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1205

namespace Stage1206

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21060,.truncation 4⟩, ⟨26773,.truncation 2⟩, ⟨31132,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23967,.truncation 3⟩, ⟨29126,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21040,.truncation 4⟩, ⟨25932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31932,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23790,.truncation 3⟩, ⟨23791,.neighbor⟩, ⟨23792,.truncation 3⟩, ⟨23967,.neighbor⟩, ⟨28738,.truncation 1⟩, ⟨29126,.neighbor⟩, ⟨29578,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21021,.truncation 4⟩, ⟨25932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32732,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23784,.truncation 3⟩, ⟨23785,.neighbor⟩, ⟨23787,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨23967,.neighbor⟩, ⟨28738,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21002,.truncation 4⟩, ⟨25932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33532,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23717,.truncation 3⟩, ⟨23718,.neighbor⟩, ⟨23720,.truncation 3⟩, ⟨23721,.neighbor⟩, ⟨23722,.truncation 3⟩, ⟨23967,.neighbor⟩, ⟨28738,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1206

private def plans : List Plan := [⟨Stage1205.overrides,Stage1205.pieces⟩, ⟨Stage1206.overrides,Stage1206.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1206 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2805 (ordinaryHeadBands% 2805,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1204 Rebate800OrdinaryScanReads1202To1204.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1204<headSlot k) (high : headSlot k≤1206) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1205 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1206 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1205=2805 by decide +kernel] at lower
  rw [show firstHeadScore 1206=2806 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2805≤k := lower.trans starts
  have beforeEnd : k<2814 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1204 1206
    Rebate800OrdinaryScanReads1202To1204.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1204To1206

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1206To1208

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1207

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21062,.truncation 4⟩, ⟨26771,.truncation 2⟩, ⟨31131,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23964,.truncation 3⟩, ⟨29124,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21043,.truncation 4⟩, ⟨25930,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31931,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23788,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨23964,.neighbor⟩, ⟨28736,.truncation 1⟩, ⟨29124,.neighbor⟩, ⟨29577,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21025,.truncation 4⟩, ⟨25930,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32731,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23779,.truncation 3⟩, ⟨23781,.neighbor⟩, ⟨23784,.truncation 3⟩, ⟨23785,.neighbor⟩, ⟨23787,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨23964,.neighbor⟩, ⟨28736,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21007,.truncation 4⟩, ⟨25930,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33531,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23715,.truncation 3⟩, ⟨23716,.neighbor⟩, ⟨23717,.truncation 3⟩, ⟨23964,.neighbor⟩, ⟨28736,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1207

namespace Stage1208

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21059,.truncation 4⟩, ⟨26768,.truncation 2⟩, ⟨31130,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23960,.truncation 3⟩, ⟨29122,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21041,.truncation 4⟩, ⟨25927,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31930,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23784,.truncation 3⟩, ⟨23785,.neighbor⟩, ⟨23787,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨23960,.neighbor⟩, ⟨28734,.truncation 1⟩, ⟨29122,.neighbor⟩, ⟨29576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21023,.truncation 4⟩, ⟨25927,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32730,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23779,.truncation 3⟩, ⟨23781,.neighbor⟩, ⟨23783,.truncation 3⟩, ⟨23960,.neighbor⟩, ⟨28734,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21005,.truncation 4⟩, ⟨25927,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33530,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23702,.truncation 3⟩, ⟨23704,.neighbor⟩, ⟨23709,.truncation 3⟩, ⟨23710,.neighbor⟩, ⟨23712,.truncation 3⟩, ⟨23714,.neighbor⟩, ⟨23715,.truncation 3⟩, ⟨23716,.neighbor⟩, ⟨23717,.truncation 3⟩, ⟨23960,.neighbor⟩, ⟨28734,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1208

private def plans : List Plan := [⟨Stage1207.overrides,Stage1207.pieces⟩, ⟨Stage1208.overrides,Stage1208.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1208 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2807 (ordinaryHeadBands% 2807,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1206 Rebate800OrdinaryScanReads1204To1206.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1206<headSlot k) (high : headSlot k≤1208) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1207 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1208 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1207=2807 by decide +kernel] at lower
  rw [show firstHeadScore 1208=2808 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2807≤k := lower.trans starts
  have beforeEnd : k<2816 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1206 1208
    Rebate800OrdinaryScanReads1204To1206.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1206To1208

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1208To1210

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1209

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21059,.truncation 4⟩, ⟨26766,.truncation 2⟩, ⟨31129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23957,.truncation 3⟩, ⟨29120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21041,.truncation 4⟩, ⟨25924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23779,.truncation 3⟩, ⟨23781,.neighbor⟩, ⟨23783,.truncation 3⟩, ⟨23785,.neighbor⟩, ⟨23787,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨23957,.neighbor⟩, ⟨28732,.truncation 1⟩, ⟨29120,.neighbor⟩, ⟨29574,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21024,.truncation 4⟩, ⟨25924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23778,.truncation 3⟩, ⟨23781,.neighbor⟩, ⟨23782,.truncation 3⟩, ⟨23957,.neighbor⟩, ⟨28732,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21007,.truncation 4⟩, ⟨25924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23702,.truncation 3⟩, ⟨23704,.neighbor⟩, ⟨23709,.truncation 3⟩, ⟨23957,.neighbor⟩, ⟨28732,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1209

namespace Stage1210

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21053,.truncation 4⟩, ⟨26764,.truncation 2⟩, ⟨31128,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23954,.truncation 3⟩, ⟨29118,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21035,.truncation 4⟩, ⟨25921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31928,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23779,.truncation 3⟩, ⟨23781,.neighbor⟩, ⟨23782,.truncation 3⟩, ⟨23954,.neighbor⟩, ⟨28729,.truncation 1⟩, ⟨29118,.neighbor⟩, ⟨29573,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21018,.truncation 4⟩, ⟨25921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32728,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23776,.truncation 3⟩, ⟨23777,.neighbor⟩, ⟨23778,.truncation 3⟩, ⟨23954,.neighbor⟩, ⟨28729,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21000,.truncation 4⟩, ⟨25921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33528,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23701,.truncation 3⟩, ⟨23704,.neighbor⟩, ⟨23709,.truncation 3⟩, ⟨23954,.neighbor⟩, ⟨28729,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1210

private def plans : List Plan := [⟨Stage1209.overrides,Stage1209.pieces⟩, ⟨Stage1210.overrides,Stage1210.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1210 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2809 (ordinaryHeadBands% 2809,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1208 Rebate800OrdinaryScanReads1206To1208.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1208<headSlot k) (high : headSlot k≤1210) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1209 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1210 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1209=2809 by decide +kernel] at lower
  rw [show firstHeadScore 1210=2810 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2809≤k := lower.trans starts
  have beforeEnd : k<2818 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1208 1210
    Rebate800OrdinaryScanReads1206To1208.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1208To1210

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1210To1212

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1211

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21048,.truncation 4⟩, ⟨26761,.truncation 2⟩, ⟨31127,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23950,.truncation 3⟩, ⟨29116,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21029,.truncation 4⟩, ⟨25918,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31927,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23776,.truncation 3⟩, ⟨23777,.neighbor⟩, ⟨23778,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨28727,.truncation 1⟩, ⟨29116,.neighbor⟩, ⟨29572,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21011,.truncation 4⟩, ⟨25918,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32727,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23775,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨28727,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20994,.truncation 4⟩, ⟨25918,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33527,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23700,.truncation 3⟩, ⟨23704,.neighbor⟩, ⟨23709,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨28727,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1211

namespace Stage1212

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21040,.truncation 4⟩, ⟨26759,.truncation 2⟩, ⟨31126,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23947,.truncation 3⟩, ⟨29114,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21022,.truncation 4⟩, ⟨25915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31926,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23775,.truncation 3⟩, ⟨23777,.neighbor⟩, ⟨23778,.truncation 3⟩, ⟨23947,.neighbor⟩, ⟨28725,.truncation 1⟩, ⟨29114,.neighbor⟩, ⟨29570,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21003,.truncation 4⟩, ⟨25915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32726,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23772,.truncation 3⟩, ⟨23773,.neighbor⟩, ⟨23775,.truncation 3⟩, ⟨23947,.neighbor⟩, ⟨28725,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20985,.truncation 4⟩, ⟨25915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33526,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23700,.truncation 3⟩, ⟨23947,.neighbor⟩, ⟨28725,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1212

private def plans : List Plan := [⟨Stage1211.overrides,Stage1211.pieces⟩, ⟨Stage1212.overrides,Stage1212.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1212 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2811 (ordinaryHeadBands% 2811,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1210 Rebate800OrdinaryScanReads1208To1210.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1210<headSlot k) (high : headSlot k≤1212) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1211 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1212 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1211=2811 by decide +kernel] at lower
  rw [show firstHeadScore 1212=2812 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2811≤k := lower.trans starts
  have beforeEnd : k<2820 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1210 1212
    Rebate800OrdinaryScanReads1208To1210.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1210To1212

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1212To1214

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1213

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21036,.truncation 4⟩, ⟨26757,.truncation 2⟩, ⟨31125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23944,.truncation 3⟩, ⟨29112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21017,.truncation 4⟩, ⟨25912,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23775,.truncation 3⟩, ⟨23944,.neighbor⟩, ⟨28724,.truncation 1⟩, ⟨29112,.neighbor⟩, ⟨29569,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20999,.truncation 4⟩, ⟨25912,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23771,.truncation 3⟩, ⟨23944,.neighbor⟩, ⟨28724,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20981,.truncation 4⟩, ⟨25912,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23691,.truncation 3⟩, ⟨23692,.neighbor⟩, ⟨23693,.truncation 3⟩, ⟨23694,.neighbor⟩, ⟨23697,.truncation 3⟩, ⟨23699,.neighbor⟩, ⟨23700,.truncation 3⟩, ⟨23944,.neighbor⟩, ⟨28724,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1213

namespace Stage1214

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21028,.truncation 4⟩, ⟨26754,.truncation 2⟩, ⟨31124,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23940,.truncation 3⟩, ⟨29110,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21010,.truncation 4⟩, ⟨25909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31924,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23772,.truncation 3⟩, ⟨23773,.neighbor⟩, ⟨23775,.truncation 3⟩, ⟨23940,.neighbor⟩, ⟨28722,.truncation 1⟩, ⟨29110,.neighbor⟩, ⟨29568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20990,.truncation 4⟩, ⟨25909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32724,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23768,.truncation 3⟩, ⟨23769,.neighbor⟩, ⟨23770,.truncation 3⟩, ⟨23940,.neighbor⟩, ⟨28722,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20972,.truncation 4⟩, ⟨25909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33524,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23691,.truncation 3⟩, ⟨23696,.neighbor⟩, ⟨23697,.truncation 3⟩, ⟨23940,.neighbor⟩, ⟨28722,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1214

private def plans : List Plan := [⟨Stage1213.overrides,Stage1213.pieces⟩, ⟨Stage1214.overrides,Stage1214.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1214 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2813 (ordinaryHeadBands% 2813,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1212 Rebate800OrdinaryScanReads1210To1212.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1212<headSlot k) (high : headSlot k≤1214) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1213 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1214 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1213=2813 by decide +kernel] at lower
  rw [show firstHeadScore 1214=2814 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2813≤k := lower.trans starts
  have beforeEnd : k<2822 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1212 1214
    Rebate800OrdinaryScanReads1210To1212.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1212To1214

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1214To1216

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1215

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21033,.truncation 4⟩, ⟨26752,.truncation 2⟩, ⟨31123,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23937,.truncation 3⟩, ⟨29108,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21015,.truncation 4⟩, ⟨25906,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31923,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23771,.truncation 3⟩, ⟨23937,.neighbor⟩, ⟨28720,.truncation 1⟩, ⟨29108,.neighbor⟩, ⟨29566,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20998,.truncation 4⟩, ⟨25906,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32723,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23763,.truncation 3⟩, ⟨23764,.neighbor⟩, ⟨23767,.truncation 3⟩, ⟨23937,.neighbor⟩, ⟨28720,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20981,.truncation 4⟩, ⟨25906,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33523,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23691,.truncation 3⟩, ⟨23696,.neighbor⟩, ⟨23697,.truncation 3⟩, ⟨23937,.neighbor⟩, ⟨28720,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1215

namespace Stage1216

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21027,.truncation 4⟩, ⟨26750,.truncation 2⟩, ⟨31122,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨23934,.truncation 3⟩, ⟨29106,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21009,.truncation 4⟩, ⟨25903,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31922,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23767,.truncation 3⟩, ⟨23934,.neighbor⟩, ⟨28717,.truncation 1⟩, ⟨29106,.neighbor⟩, ⟨29565,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20992,.truncation 4⟩, ⟨25903,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32722,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23760,.truncation 3⟩, ⟨23761,.neighbor⟩, ⟨23762,.truncation 3⟩, ⟨23766,.neighbor⟩, ⟨23767,.truncation 3⟩, ⟨23934,.neighbor⟩, ⟨28717,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20974,.truncation 4⟩, ⟨25903,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33522,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23682,.truncation 3⟩, ⟨23683,.neighbor⟩, ⟨23685,.truncation 3⟩, ⟨23686,.neighbor⟩, ⟨23687,.truncation 3⟩, ⟨23688,.neighbor⟩, ⟨23690,.truncation 3⟩, ⟨23934,.neighbor⟩, ⟨28717,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1216

private def plans : List Plan := [⟨Stage1215.overrides,Stage1215.pieces⟩, ⟨Stage1216.overrides,Stage1216.pieces⟩]

def packed := Rebate800OrdinaryBoundary1216.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2815 (ordinaryHeadBands% 2815,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1214 Rebate800OrdinaryScanReads1212To1214.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1214<headSlot k) (high : headSlot k≤1216) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1215 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1216 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1215=2815 by decide +kernel] at lower
  rw [show firstHeadScore 1216=2816 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2815≤k := lower.trans starts
  have beforeEnd : k<2824 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1214 1216
    Rebate800OrdinaryScanReads1212To1214.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1214To1216

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1190To1216

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1190 1216 Rebate800OrdinaryBoundary1190.packed Rebate800OrdinaryBoundary1216.packed :=
  ((((((((((((Rebate800OrdinaryScanReads1190To1192.block).append Rebate800OrdinaryScanReads1192To1194.block).append Rebate800OrdinaryScanReads1194To1196.block).append Rebate800OrdinaryScanReads1196To1198.block).append Rebate800OrdinaryScanReads1198To1200.block).append Rebate800OrdinaryScanReads1200To1202.block).append Rebate800OrdinaryScanReads1202To1204.block).append Rebate800OrdinaryScanReads1204To1206.block).append Rebate800OrdinaryScanReads1206To1208.block).append Rebate800OrdinaryScanReads1208To1210.block).append Rebate800OrdinaryScanReads1210To1212.block).append Rebate800OrdinaryScanReads1212To1214.block).append Rebate800OrdinaryScanReads1214To1216.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1190To1216
