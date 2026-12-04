import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1256
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1288

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1256To1258

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1257

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20413,.truncation 4⟩, ⟨26374,.truncation 2⟩, ⟨30958,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10845,.truncation 5⟩, ⟨23394,.truncation 3⟩, ⟨28778,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20412,.truncation 4⟩, ⟨25413,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31758,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10703,.truncation 5⟩, ⟨22516,.truncation 3⟩, ⟨23394,.neighbor⟩, ⟨28389,.truncation 1⟩, ⟨28778,.neighbor⟩, ⟨29352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20412,.truncation 4⟩, ⟨25413,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32558,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10569,.truncation 5⟩, ⟨22515,.truncation 3⟩, ⟨23394,.neighbor⟩, ⟨28389,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20411,.truncation 4⟩, ⟨25413,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33358,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22499,.truncation 3⟩, ⟨23394,.neighbor⟩, ⟨28389,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1257

namespace Stage1258

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20396,.truncation 4⟩, ⟨26365,.truncation 2⟩, ⟨30954,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10813,.truncation 5⟩, ⟨23381,.truncation 3⟩, ⟨28770,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20395,.truncation 4⟩, ⟨25401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31754,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10669,.truncation 5⟩, ⟨22500,.truncation 3⟩, ⟨23381,.neighbor⟩, ⟨28381,.truncation 1⟩, ⟨28770,.neighbor⟩, ⟨29346,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20395,.truncation 4⟩, ⟨25401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32554,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10552,.truncation 5⟩, ⟨22500,.truncation 3⟩, ⟨23381,.neighbor⟩, ⟨28381,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20394,.truncation 4⟩, ⟨25401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33354,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22483,.truncation 3⟩, ⟨23381,.neighbor⟩, ⟨28381,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1258

private def plans : List Plan := [⟨Stage1257.overrides,Stage1257.pieces⟩, ⟨Stage1258.overrides,Stage1258.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1258 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2980 (ordinaryHeadBands% 2980,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1256 Rebate800OrdinaryBoundary1256.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1256<headSlot k) (high : headSlot k≤1258) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1257 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1258 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1257=2980 by decide +kernel] at lower
  rw [show firstHeadScore 1258=2984 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2980≤k := lower.trans starts
  have beforeEnd : k<2992 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1256 1258
    Rebate800OrdinaryBoundary1256.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1256To1258

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1258To1260

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1259

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20379,.truncation 4⟩, ⟨26356,.truncation 2⟩, ⟨30950,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10804,.truncation 5⟩, ⟨23368,.truncation 3⟩, ⟨28762,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20378,.truncation 4⟩, ⟨25389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31750,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10636,.truncation 5⟩, ⟨22484,.truncation 3⟩, ⟨23368,.neighbor⟩, ⟨28373,.truncation 1⟩, ⟨28762,.neighbor⟩, ⟨29341,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20377,.truncation 4⟩, ⟨25389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32550,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10518,.truncation 5⟩, ⟨22484,.truncation 3⟩, ⟨23368,.neighbor⟩, ⟨28373,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20377,.truncation 4⟩, ⟨25389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33350,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22467,.truncation 3⟩, ⟨23368,.neighbor⟩, ⟨28373,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1259

namespace Stage1260

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20362,.truncation 4⟩, ⟨26347,.truncation 2⟩, ⟨30946,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10773,.truncation 5⟩, ⟨23355,.truncation 3⟩, ⟨28754,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20361,.truncation 4⟩, ⟨25377,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31746,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10617,.truncation 5⟩, ⟨22468,.truncation 3⟩, ⟨23355,.neighbor⟩, ⟨28365,.truncation 1⟩, ⟨28754,.neighbor⟩, ⟨29336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20360,.truncation 4⟩, ⟨25377,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32546,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10483,.truncation 5⟩, ⟨22468,.truncation 3⟩, ⟨23355,.neighbor⟩, ⟨28365,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20360,.truncation 4⟩, ⟨25377,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33346,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22451,.truncation 3⟩, ⟨23355,.neighbor⟩, ⟨28365,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1260

private def plans : List Plan := [⟨Stage1259.overrides,Stage1259.pieces⟩, ⟨Stage1260.overrides,Stage1260.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1260 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2988 (ordinaryHeadBands% 2988,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1258 Rebate800OrdinaryScanReads1256To1258.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1258<headSlot k) (high : headSlot k≤1260) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1259 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1260 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1259=2988 by decide +kernel] at lower
  rw [show firstHeadScore 1260=2992 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2988≤k := lower.trans starts
  have beforeEnd : k<3000 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1258 1260
    Rebate800OrdinaryScanReads1256To1258.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1258To1260

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1260To1262

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1261

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20344,.truncation 4⟩, ⟨26338,.truncation 2⟩, ⟨30942,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10741,.truncation 5⟩, ⟨23342,.truncation 3⟩, ⟨28746,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20344,.truncation 4⟩, ⟨25365,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31742,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10594,.truncation 5⟩, ⟨22452,.truncation 3⟩, ⟨23342,.neighbor⟩, ⟨28357,.truncation 1⟩, ⟨28746,.neighbor⟩, ⟨29331,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20343,.truncation 4⟩, ⟨25365,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32542,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10449,.truncation 5⟩, ⟨22452,.truncation 3⟩, ⟨23342,.neighbor⟩, ⟨28357,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20342,.truncation 4⟩, ⟨25365,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33342,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22435,.truncation 3⟩, ⟨23342,.neighbor⟩, ⟨28357,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1261

namespace Stage1262

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20327,.truncation 4⟩, ⟨26328,.truncation 2⟩, ⟨30938,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10709,.truncation 5⟩, ⟨23328,.truncation 3⟩, ⟨28738,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20326,.truncation 4⟩, ⟨25353,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31738,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10561,.truncation 5⟩, ⟨22436,.truncation 3⟩, ⟨23328,.neighbor⟩, ⟨28349,.truncation 1⟩, ⟨28738,.neighbor⟩, ⟨29326,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20326,.truncation 4⟩, ⟨25353,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32538,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10419,.truncation 5⟩, ⟨22436,.truncation 3⟩, ⟨23328,.neighbor⟩, ⟨28349,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20325,.truncation 4⟩, ⟨25353,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33338,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22419,.truncation 3⟩, ⟨23328,.neighbor⟩, ⟨28349,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1262

private def plans : List Plan := [⟨Stage1261.overrides,Stage1261.pieces⟩, ⟨Stage1262.overrides,Stage1262.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1262 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2996 (ordinaryHeadBands% 2996,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1260 Rebate800OrdinaryScanReads1258To1260.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1260<headSlot k) (high : headSlot k≤1262) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1261 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1262 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1261=2996 by decide +kernel] at lower
  rw [show firstHeadScore 1262=3000 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2996≤k := lower.trans starts
  have beforeEnd : k<3008 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1260 1262
    Rebate800OrdinaryScanReads1258To1260.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1260To1262

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1262To1264

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1263

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20310,.truncation 4⟩, ⟨26319,.truncation 2⟩, ⟨30934,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10677,.truncation 5⟩, ⟨23316,.truncation 3⟩, ⟨28730,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20309,.truncation 4⟩, ⟨25341,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31734,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10528,.truncation 5⟩, ⟨22420,.truncation 3⟩, ⟨23316,.neighbor⟩, ⟨28341,.truncation 1⟩, ⟨28730,.neighbor⟩, ⟨29320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20308,.truncation 4⟩, ⟨25341,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32534,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10405,.truncation 5⟩, ⟨22420,.truncation 3⟩, ⟨23316,.neighbor⟩, ⟨28341,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20308,.truncation 4⟩, ⟨25341,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33334,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22403,.truncation 3⟩, ⟨23316,.neighbor⟩, ⟨28341,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1263

namespace Stage1264

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20293,.truncation 4⟩, ⟨26310,.truncation 2⟩, ⟨30930,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10645,.truncation 5⟩, ⟨23302,.truncation 3⟩, ⟨28722,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20292,.truncation 4⟩, ⟨25329,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31730,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10494,.truncation 5⟩, ⟨22404,.truncation 3⟩, ⟨23302,.neighbor⟩, ⟨28333,.truncation 1⟩, ⟨28722,.neighbor⟩, ⟨29315,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20291,.truncation 4⟩, ⟨25329,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32530,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10371,.truncation 5⟩, ⟨22404,.truncation 3⟩, ⟨23302,.neighbor⟩, ⟨28333,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20290,.truncation 4⟩, ⟨25329,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33330,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22388,.truncation 3⟩, ⟨23302,.neighbor⟩, ⟨28333,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1264

private def plans : List Plan := [⟨Stage1263.overrides,Stage1263.pieces⟩, ⟨Stage1264.overrides,Stage1264.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1264 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3004 (ordinaryHeadBands% 3004,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1262 Rebate800OrdinaryScanReads1260To1262.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1262<headSlot k) (high : headSlot k≤1264) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1263 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1264 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1263=3004 by decide +kernel] at lower
  rw [show firstHeadScore 1264=3008 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3004≤k := lower.trans starts
  have beforeEnd : k<3016 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1262 1264
    Rebate800OrdinaryScanReads1260To1262.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1262To1264

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1264To1266

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1265

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20276,.truncation 4⟩, ⟨26301,.truncation 2⟩, ⟨30926,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10613,.truncation 5⟩, ⟨23289,.truncation 3⟩, ⟨28714,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20275,.truncation 4⟩, ⟨25317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31726,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10461,.truncation 5⟩, ⟨22388,.truncation 3⟩, ⟨23289,.neighbor⟩, ⟨28325,.truncation 1⟩, ⟨28714,.neighbor⟩, ⟨29310,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20274,.truncation 4⟩, ⟨25317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32526,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10336,.truncation 5⟩, ⟨22388,.truncation 3⟩, ⟨23289,.neighbor⟩, ⟨28325,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20273,.truncation 4⟩, ⟨25317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33326,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22372,.truncation 3⟩, ⟨23289,.neighbor⟩, ⟨28325,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1265

namespace Stage1266

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20258,.truncation 4⟩, ⟨26292,.truncation 2⟩, ⟨30922,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10580,.truncation 5⟩, ⟨23276,.truncation 3⟩, ⟨28706,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20258,.truncation 4⟩, ⟨25305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31722,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10434,.truncation 5⟩, ⟨22373,.truncation 3⟩, ⟨23276,.neighbor⟩, ⟨28317,.truncation 1⟩, ⟨28706,.neighbor⟩, ⟨29305,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20257,.truncation 4⟩, ⟨25305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32522,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10302,.truncation 5⟩, ⟨22372,.truncation 3⟩, ⟨23276,.neighbor⟩, ⟨28317,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20256,.truncation 4⟩, ⟨25305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33322,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22356,.truncation 3⟩, ⟨23276,.neighbor⟩, ⟨28317,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1266

private def plans : List Plan := [⟨Stage1265.overrides,Stage1265.pieces⟩, ⟨Stage1266.overrides,Stage1266.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1266 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3012 (ordinaryHeadBands% 3012,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1264 Rebate800OrdinaryScanReads1262To1264.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1264<headSlot k) (high : headSlot k≤1266) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1265 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1266 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1265=3012 by decide +kernel] at lower
  rw [show firstHeadScore 1266=3016 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3012≤k := lower.trans starts
  have beforeEnd : k<3024 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1264 1266
    Rebate800OrdinaryScanReads1262To1264.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1264To1266

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1266To1268

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1267

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20241,.truncation 4⟩, ⟨26282,.truncation 2⟩, ⟨30918,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10572,.truncation 5⟩, ⟨23263,.truncation 3⟩, ⟨28698,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20240,.truncation 4⟩, ⟨25293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31718,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10419,.truncation 5⟩, ⟨22357,.truncation 3⟩, ⟨23263,.neighbor⟩, ⟨28309,.truncation 1⟩, ⟨28698,.neighbor⟩, ⟨29300,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20240,.truncation 4⟩, ⟨25293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32518,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10268,.truncation 5⟩, ⟨22356,.truncation 3⟩, ⟨23263,.neighbor⟩, ⟨28309,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20239,.truncation 4⟩, ⟨25293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33318,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22340,.truncation 3⟩, ⟨23263,.neighbor⟩, ⟨28309,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1267

namespace Stage1268

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20224,.truncation 4⟩, ⟨26273,.truncation 2⟩, ⟨30914,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10541,.truncation 5⟩, ⟨23250,.truncation 3⟩, ⟨28690,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20223,.truncation 4⟩, ⟨25281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31714,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10386,.truncation 5⟩, ⟨22341,.truncation 3⟩, ⟨23250,.neighbor⟩, ⟨28301,.truncation 1⟩, ⟨28690,.neighbor⟩, ⟨29294,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20222,.truncation 4⟩, ⟨25281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32514,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10258,.truncation 5⟩, ⟨22341,.truncation 3⟩, ⟨23250,.neighbor⟩, ⟨28301,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20222,.truncation 4⟩, ⟨25281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33314,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22324,.truncation 3⟩, ⟨23250,.neighbor⟩, ⟨28301,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1268

private def plans : List Plan := [⟨Stage1267.overrides,Stage1267.pieces⟩, ⟨Stage1268.overrides,Stage1268.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1268 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3020 (ordinaryHeadBands% 3020,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1266 Rebate800OrdinaryScanReads1264To1266.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1266<headSlot k) (high : headSlot k≤1268) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1267 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1268 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1267=3020 by decide +kernel] at lower
  rw [show firstHeadScore 1268=3024 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3020≤k := lower.trans starts
  have beforeEnd : k<3032 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1266 1268
    Rebate800OrdinaryScanReads1264To1266.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1266To1268

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1268To1270

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1269

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20207,.truncation 4⟩, ⟨26264,.truncation 2⟩, ⟨30910,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10509,.truncation 5⟩, ⟨23236,.truncation 3⟩, ⟨28682,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20206,.truncation 4⟩, ⟨25269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31710,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10353,.truncation 5⟩, ⟨22325,.truncation 3⟩, ⟨23236,.neighbor⟩, ⟨28293,.truncation 1⟩, ⟨28682,.neighbor⟩, ⟨29290,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20205,.truncation 4⟩, ⟨25269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32510,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10224,.truncation 5⟩, ⟨22325,.truncation 3⟩, ⟨23236,.neighbor⟩, ⟨28293,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20204,.truncation 4⟩, ⟨25269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33310,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22308,.truncation 3⟩, ⟨23236,.neighbor⟩, ⟨28293,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1269

namespace Stage1270

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20190,.truncation 4⟩, ⟨26255,.truncation 2⟩, ⟨30906,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10477,.truncation 5⟩, ⟨23223,.truncation 3⟩, ⟨28674,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20189,.truncation 4⟩, ⟨25257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31706,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10320,.truncation 5⟩, ⟨22310,.truncation 3⟩, ⟨22315,.neighbor⟩, ⟨22316,.truncation 3⟩, ⟨23223,.neighbor⟩, ⟨28285,.truncation 1⟩, ⟨28674,.neighbor⟩, ⟨29284,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20188,.truncation 4⟩, ⟨25257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32506,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10190,.truncation 5⟩, ⟨22309,.truncation 3⟩, ⟨23223,.neighbor⟩, ⟨28285,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20187,.truncation 4⟩, ⟨25257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33306,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22292,.truncation 3⟩, ⟨23223,.neighbor⟩, ⟨28285,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1270

private def plans : List Plan := [⟨Stage1269.overrides,Stage1269.pieces⟩, ⟨Stage1270.overrides,Stage1270.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1270 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3028 (ordinaryHeadBands% 3028,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1268 Rebate800OrdinaryScanReads1266To1268.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1268<headSlot k) (high : headSlot k≤1270) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1269 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1270 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1269=3028 by decide +kernel] at lower
  rw [show firstHeadScore 1270=3032 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3028≤k := lower.trans starts
  have beforeEnd : k<3040 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1268 1270
    Rebate800OrdinaryScanReads1266To1268.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1268To1270

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1270To1272

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1271

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20172,.truncation 4⟩, ⟨26246,.truncation 2⟩, ⟨30902,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10445,.truncation 5⟩, ⟨23210,.truncation 3⟩, ⟨28666,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20172,.truncation 4⟩, ⟨25245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31702,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10287,.truncation 5⟩, ⟨22293,.truncation 3⟩, ⟨22294,.neighbor⟩, ⟨22295,.truncation 3⟩, ⟨22297,.neighbor⟩, ⟨22300,.truncation 3⟩, ⟨23210,.neighbor⟩, ⟨28277,.truncation 1⟩, ⟨28666,.neighbor⟩, ⟨29279,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20171,.truncation 4⟩, ⟨25245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32502,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10156,.truncation 5⟩, ⟨22293,.truncation 3⟩, ⟨23210,.neighbor⟩, ⟨28277,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20170,.truncation 4⟩, ⟨25245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33302,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22276,.truncation 3⟩, ⟨23210,.neighbor⟩, ⟨28277,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1271

namespace Stage1272

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20155,.truncation 4⟩, ⟨26236,.truncation 2⟩, ⟨30898,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10413,.truncation 5⟩, ⟨23197,.truncation 3⟩, ⟨28658,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20154,.truncation 4⟩, ⟨25233,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31698,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10254,.truncation 5⟩, ⟨22290,.truncation 3⟩, ⟨23197,.neighbor⟩, ⟨28269,.truncation 1⟩, ⟨28658,.neighbor⟩, ⟨29274,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20154,.truncation 4⟩, ⟨25233,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32498,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10121,.truncation 5⟩, ⟨22278,.truncation 3⟩, ⟨23197,.neighbor⟩, ⟨28269,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20153,.truncation 4⟩, ⟨25233,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33298,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22260,.truncation 3⟩, ⟨23197,.neighbor⟩, ⟨28269,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1272

private def plans : List Plan := [⟨Stage1271.overrides,Stage1271.pieces⟩, ⟨Stage1272.overrides,Stage1272.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1272 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3036 (ordinaryHeadBands% 3036,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1270 Rebate800OrdinaryScanReads1268To1270.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1270<headSlot k) (high : headSlot k≤1272) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1271 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1272 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1271=3036 by decide +kernel] at lower
  rw [show firstHeadScore 1272=3040 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3036≤k := lower.trans starts
  have beforeEnd : k<3048 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1270 1272
    Rebate800OrdinaryScanReads1268To1270.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1270To1272

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1272To1274

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1273

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20138,.truncation 4⟩, ⟨26227,.truncation 2⟩, ⟨30894,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10381,.truncation 5⟩, ⟨23184,.truncation 3⟩, ⟨28650,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20137,.truncation 4⟩, ⟨25221,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31694,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10245,.truncation 5⟩, ⟨22275,.truncation 3⟩, ⟨23184,.neighbor⟩, ⟨28261,.truncation 1⟩, ⟨28650,.neighbor⟩, ⟨29269,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20136,.truncation 4⟩, ⟨25221,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32494,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10107,.truncation 5⟩, ⟨22261,.truncation 3⟩, ⟨22268,.neighbor⟩, ⟨22269,.truncation 3⟩, ⟨23184,.neighbor⟩, ⟨28261,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20136,.truncation 4⟩, ⟨25221,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33294,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22244,.truncation 3⟩, ⟨23184,.neighbor⟩, ⟨28261,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1273

namespace Stage1274

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20121,.truncation 4⟩, ⟨26218,.truncation 2⟩, ⟨30890,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10349,.truncation 5⟩, ⟨23170,.truncation 3⟩, ⟨28642,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20120,.truncation 4⟩, ⟨25209,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31690,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10212,.truncation 5⟩, ⟨22259,.truncation 3⟩, ⟨23170,.neighbor⟩, ⟨28253,.truncation 1⟩, ⟨28642,.neighbor⟩, ⟨29264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20119,.truncation 4⟩, ⟨25209,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32490,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10078,.truncation 5⟩, ⟨22245,.truncation 3⟩, ⟨22248,.neighbor⟩, ⟨22251,.truncation 3⟩, ⟨22253,.neighbor⟩, ⟨22255,.truncation 3⟩, ⟨22256,.neighbor⟩, ⟨22257,.truncation 3⟩, ⟨23170,.neighbor⟩, ⟨28253,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20118,.truncation 4⟩, ⟨25209,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33290,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22228,.truncation 3⟩, ⟨23170,.neighbor⟩, ⟨28253,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1274

private def plans : List Plan := [⟨Stage1273.overrides,Stage1273.pieces⟩, ⟨Stage1274.overrides,Stage1274.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1274 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3044 (ordinaryHeadBands% 3044,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1272 Rebate800OrdinaryScanReads1270To1272.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1272<headSlot k) (high : headSlot k≤1274) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1273 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1274 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1273=3044 by decide +kernel] at lower
  rw [show firstHeadScore 1274=3048 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3044≤k := lower.trans starts
  have beforeEnd : k<3056 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1272 1274
    Rebate800OrdinaryScanReads1270To1272.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1272To1274

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1274To1276

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1275

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20104,.truncation 4⟩, ⟨26209,.truncation 2⟩, ⟨30886,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10336,.truncation 5⟩, ⟨23157,.truncation 3⟩, ⟨28634,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20103,.truncation 4⟩, ⟨25197,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31686,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10179,.truncation 5⟩, ⟨22243,.truncation 3⟩, ⟨23157,.neighbor⟩, ⟨28245,.truncation 1⟩, ⟨28634,.neighbor⟩, ⟨29258,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20102,.truncation 4⟩, ⟨25197,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32486,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10044,.truncation 5⟩, ⟨22234,.truncation 3⟩, ⟨22235,.neighbor⟩, ⟨22239,.truncation 3⟩, ⟨23157,.neighbor⟩, ⟨28245,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20101,.truncation 4⟩, ⟨25197,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33286,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22212,.truncation 3⟩, ⟨23157,.neighbor⟩, ⟨28245,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1275

namespace Stage1276

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20086,.truncation 4⟩, ⟨26200,.truncation 2⟩, ⟨30882,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10309,.truncation 5⟩, ⟨23144,.truncation 3⟩, ⟨28626,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20086,.truncation 4⟩, ⟨25185,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31682,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10146,.truncation 5⟩, ⟨22227,.truncation 3⟩, ⟨23144,.neighbor⟩, ⟨28237,.truncation 1⟩, ⟨28626,.neighbor⟩, ⟨29253,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20085,.truncation 4⟩, ⟨25185,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32482,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10009,.truncation 5⟩, ⟨22220,.truncation 3⟩, ⟨22221,.neighbor⟩, ⟨22226,.truncation 3⟩, ⟨23144,.neighbor⟩, ⟨28237,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20084,.truncation 4⟩, ⟨25185,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33282,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22196,.truncation 3⟩, ⟨23144,.neighbor⟩, ⟨28237,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1276

private def plans : List Plan := [⟨Stage1275.overrides,Stage1275.pieces⟩, ⟨Stage1276.overrides,Stage1276.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1276 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3052 (ordinaryHeadBands% 3052,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1274 Rebate800OrdinaryScanReads1272To1274.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1274<headSlot k) (high : headSlot k≤1276) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1275 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1276 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1275=3052 by decide +kernel] at lower
  rw [show firstHeadScore 1276=3056 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3052≤k := lower.trans starts
  have beforeEnd : k<3064 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1274 1276
    Rebate800OrdinaryScanReads1272To1274.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1274To1276

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1276To1278

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1277

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20069,.truncation 4⟩, ⟨26191,.truncation 2⟩, ⟨30878,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10277,.truncation 5⟩, ⟨23131,.truncation 3⟩, ⟨28618,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20068,.truncation 4⟩, ⟨25173,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31678,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10113,.truncation 5⟩, ⟨22211,.truncation 3⟩, ⟨23131,.neighbor⟩, ⟨28229,.truncation 1⟩, ⟨28618,.neighbor⟩, ⟨29248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20068,.truncation 4⟩, ⟨25173,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32478,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9975,.truncation 5⟩, ⟨22211,.truncation 3⟩, ⟨23131,.neighbor⟩, ⟨28229,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20067,.truncation 4⟩, ⟨25173,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33278,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22180,.truncation 3⟩, ⟨23131,.neighbor⟩, ⟨28229,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1277

namespace Stage1278

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20052,.truncation 4⟩, ⟨26182,.truncation 2⟩, ⟨30874,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10245,.truncation 5⟩, ⟨23118,.truncation 3⟩, ⟨28610,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20051,.truncation 4⟩, ⟨25161,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31674,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10080,.truncation 5⟩, ⟨22195,.truncation 3⟩, ⟨23118,.neighbor⟩, ⟨28221,.truncation 1⟩, ⟨28610,.neighbor⟩, ⟨29243,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20050,.truncation 4⟩, ⟨25161,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32474,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9953,.truncation 5⟩, ⟨22195,.truncation 3⟩, ⟨23118,.neighbor⟩, ⟨28221,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20050,.truncation 4⟩, ⟨25161,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33274,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22164,.truncation 3⟩, ⟨23118,.neighbor⟩, ⟨28221,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1278

private def plans : List Plan := [⟨Stage1277.overrides,Stage1277.pieces⟩, ⟨Stage1278.overrides,Stage1278.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1278 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3060 (ordinaryHeadBands% 3060,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1276 Rebate800OrdinaryScanReads1274To1276.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1276<headSlot k) (high : headSlot k≤1278) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1277 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1278 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1277=3060 by decide +kernel] at lower
  rw [show firstHeadScore 1278=3064 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3060≤k := lower.trans starts
  have beforeEnd : k<3072 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1276 1278
    Rebate800OrdinaryScanReads1274To1276.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1276To1278

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1278To1280

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1279

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20035,.truncation 4⟩, ⟨26172,.truncation 2⟩, ⟨30870,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10213,.truncation 5⟩, ⟨23105,.truncation 3⟩, ⟨28602,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20034,.truncation 4⟩, ⟨25149,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31670,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10059,.truncation 5⟩, ⟨22179,.truncation 3⟩, ⟨23105,.neighbor⟩, ⟨28213,.truncation 1⟩, ⟨28602,.neighbor⟩, ⟨29238,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20033,.truncation 4⟩, ⟨25149,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32470,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9932,.truncation 5⟩, ⟨22179,.truncation 3⟩, ⟨23105,.neighbor⟩, ⟨28213,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20032,.truncation 4⟩, ⟨25149,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33270,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22148,.truncation 3⟩, ⟨23105,.neighbor⟩, ⟨28213,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1279

namespace Stage1280

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20018,.truncation 4⟩, ⟨26163,.truncation 2⟩, ⟨30866,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10181,.truncation 5⟩, ⟨23092,.truncation 3⟩, ⟨28594,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20017,.truncation 4⟩, ⟨25137,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31666,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10039,.truncation 5⟩, ⟨22163,.truncation 3⟩, ⟨23092,.neighbor⟩, ⟨28205,.truncation 1⟩, ⟨28594,.neighbor⟩, ⟨29232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20016,.truncation 4⟩, ⟨25137,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32466,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9898,.truncation 5⟩, ⟨22163,.truncation 3⟩, ⟨23092,.neighbor⟩, ⟨28205,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20015,.truncation 4⟩, ⟨25137,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33266,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22132,.truncation 3⟩, ⟨23092,.neighbor⟩, ⟨28205,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1280

private def plans : List Plan := [⟨Stage1279.overrides,Stage1279.pieces⟩, ⟨Stage1280.overrides,Stage1280.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1280 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3068 (ordinaryHeadBands% 3068,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1278 Rebate800OrdinaryScanReads1276To1278.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1278<headSlot k) (high : headSlot k≤1280) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1279 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1280 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1279=3068 by decide +kernel] at lower
  rw [show firstHeadScore 1280=3072 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3068≤k := lower.trans starts
  have beforeEnd : k<3080 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1278 1280
    Rebate800OrdinaryScanReads1276To1278.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1278To1280

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1280To1282

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1281

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20000,.truncation 4⟩, ⟨26154,.truncation 2⟩, ⟨30862,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10149,.truncation 5⟩, ⟨23078,.truncation 3⟩, ⟨28586,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20000,.truncation 4⟩, ⟨25125,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31662,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10006,.truncation 5⟩, ⟨22147,.truncation 3⟩, ⟨23078,.neighbor⟩, ⟨28197,.truncation 1⟩, ⟨28586,.neighbor⟩, ⟨29227,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19999,.truncation 4⟩, ⟨25125,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32462,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9864,.truncation 5⟩, ⟨22147,.truncation 3⟩, ⟨23078,.neighbor⟩, ⟨28197,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19998,.truncation 4⟩, ⟨25125,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33262,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22116,.truncation 3⟩, ⟨23078,.neighbor⟩, ⟨28197,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1281

namespace Stage1282

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19983,.truncation 4⟩, ⟨26145,.truncation 2⟩, ⟨30858,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10117,.truncation 5⟩, ⟨23065,.truncation 3⟩, ⟨28578,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19982,.truncation 4⟩, ⟨25113,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31658,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨9973,.truncation 5⟩, ⟨22132,.truncation 3⟩, ⟨23065,.neighbor⟩, ⟨28189,.truncation 1⟩, ⟨28578,.neighbor⟩, ⟨29222,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19982,.truncation 4⟩, ⟨25113,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32458,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9830,.truncation 5⟩, ⟨22131,.truncation 3⟩, ⟨23065,.neighbor⟩, ⟨28189,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19981,.truncation 4⟩, ⟨25113,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33258,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22100,.truncation 3⟩, ⟨23065,.neighbor⟩, ⟨28189,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1282

private def plans : List Plan := [⟨Stage1281.overrides,Stage1281.pieces⟩, ⟨Stage1282.overrides,Stage1282.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1282 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3076 (ordinaryHeadBands% 3076,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1280 Rebate800OrdinaryScanReads1278To1280.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1280<headSlot k) (high : headSlot k≤1282) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1281 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1282 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1281=3076 by decide +kernel] at lower
  rw [show firstHeadScore 1282=3080 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3076≤k := lower.trans starts
  have beforeEnd : k<3088 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1280 1282
    Rebate800OrdinaryScanReads1278To1280.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1280To1282

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1282To1284

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1283

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19966,.truncation 4⟩, ⟨26136,.truncation 2⟩, ⟨30854,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10096,.truncation 5⟩, ⟨23052,.truncation 3⟩, ⟨28570,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19965,.truncation 4⟩, ⟨25101,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31654,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨9939,.truncation 5⟩, ⟨22116,.truncation 3⟩, ⟨23052,.neighbor⟩, ⟨28181,.truncation 1⟩, ⟨28570,.neighbor⟩, ⟨29217,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19964,.truncation 4⟩, ⟨25101,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32454,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9797,.truncation 5⟩, ⟨22115,.truncation 3⟩, ⟨23052,.neighbor⟩, ⟨28181,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19964,.truncation 4⟩, ⟨25101,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33254,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22085,.truncation 3⟩, ⟨23052,.neighbor⟩, ⟨28181,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1283

namespace Stage1284

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19949,.truncation 4⟩, ⟨26126,.truncation 2⟩, ⟨30850,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10078,.truncation 5⟩, ⟨23039,.truncation 3⟩, ⟨28562,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19948,.truncation 4⟩, ⟨25089,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31650,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨9906,.truncation 5⟩, ⟨22100,.truncation 3⟩, ⟨23039,.neighbor⟩, ⟨28173,.truncation 1⟩, ⟨28562,.neighbor⟩, ⟨29212,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19947,.truncation 4⟩, ⟨25089,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32450,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9786,.truncation 5⟩, ⟨22100,.truncation 3⟩, ⟨23039,.neighbor⟩, ⟨28173,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19946,.truncation 4⟩, ⟨25089,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33250,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22069,.truncation 3⟩, ⟨23039,.neighbor⟩, ⟨28173,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1284

private def plans : List Plan := [⟨Stage1283.overrides,Stage1283.pieces⟩, ⟨Stage1284.overrides,Stage1284.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1284 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3084 (ordinaryHeadBands% 3084,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1282 Rebate800OrdinaryScanReads1280To1282.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1282<headSlot k) (high : headSlot k≤1284) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1283 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1284 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1283=3084 by decide +kernel] at lower
  rw [show firstHeadScore 1284=3088 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3084≤k := lower.trans starts
  have beforeEnd : k<3096 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1282 1284
    Rebate800OrdinaryScanReads1280To1282.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1282To1284

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1284To1286

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1285

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19932,.truncation 4⟩, ⟨26117,.truncation 2⟩, ⟨30846,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10046,.truncation 5⟩, ⟨23026,.truncation 3⟩, ⟨28554,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19931,.truncation 4⟩, ⟨25077,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31646,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨9873,.truncation 5⟩, ⟨22084,.truncation 3⟩, ⟨23026,.neighbor⟩, ⟨28165,.truncation 1⟩, ⟨28554,.neighbor⟩, ⟨29207,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19930,.truncation 4⟩, ⟨25077,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32446,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9752,.truncation 5⟩, ⟨22084,.truncation 3⟩, ⟨23026,.neighbor⟩, ⟨28165,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19929,.truncation 4⟩, ⟨25077,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33246,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22053,.truncation 3⟩, ⟨23026,.neighbor⟩, ⟨28165,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1285

namespace Stage1286

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19914,.truncation 4⟩, ⟨26108,.truncation 2⟩, ⟨30842,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10015,.truncation 5⟩, ⟨23012,.truncation 3⟩, ⟨28546,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19914,.truncation 4⟩, ⟨25065,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31642,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨9865,.truncation 5⟩, ⟨22068,.truncation 3⟩, ⟨23012,.neighbor⟩, ⟨28157,.truncation 1⟩, ⟨28546,.neighbor⟩, ⟨29202,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19913,.truncation 4⟩, ⟨25065,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32442,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9718,.truncation 5⟩, ⟨22068,.truncation 3⟩, ⟨23012,.neighbor⟩, ⟨28157,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19912,.truncation 4⟩, ⟨25065,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33242,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22037,.truncation 3⟩, ⟨22041,.neighbor⟩, ⟨22042,.truncation 3⟩, ⟨22045,.neighbor⟩, ⟨22046,.truncation 3⟩, ⟨22047,.neighbor⟩, ⟨22048,.truncation 3⟩, ⟨22049,.neighbor⟩, ⟨22050,.truncation 3⟩, ⟨23012,.neighbor⟩, ⟨28157,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1286

private def plans : List Plan := [⟨Stage1285.overrides,Stage1285.pieces⟩, ⟨Stage1286.overrides,Stage1286.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1286 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3092 (ordinaryHeadBands% 3092,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1284 Rebate800OrdinaryScanReads1282To1284.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1284<headSlot k) (high : headSlot k≤1286) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1285 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1286 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1285=3092 by decide +kernel] at lower
  rw [show firstHeadScore 1286=3096 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3092≤k := lower.trans starts
  have beforeEnd : k<3104 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1284 1286
    Rebate800OrdinaryScanReads1282To1284.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1284To1286

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1286To1288

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1287

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19898,.truncation 4⟩, ⟨26099,.truncation 2⟩, ⟨30838,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9983,.truncation 5⟩, ⟨22999,.truncation 3⟩, ⟨28538,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19896,.truncation 4⟩, ⟨25053,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31638,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨9832,.truncation 5⟩, ⟨22052,.truncation 3⟩, ⟨22999,.neighbor⟩, ⟨28149,.truncation 1⟩, ⟨28538,.neighbor⟩, ⟨29196,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19896,.truncation 4⟩, ⟨25053,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32438,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9684,.truncation 5⟩, ⟨22052,.truncation 3⟩, ⟨22999,.neighbor⟩, ⟨28149,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19895,.truncation 4⟩, ⟨25053,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33238,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22023,.truncation 3⟩, ⟨22024,.neighbor⟩, ⟨22030,.truncation 3⟩, ⟨22031,.neighbor⟩, ⟨22033,.truncation 3⟩, ⟨22999,.neighbor⟩, ⟨28149,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1287

namespace Stage1288

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19880,.truncation 4⟩, ⟨26090,.truncation 2⟩, ⟨30834,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9951,.truncation 5⟩, ⟨22986,.truncation 3⟩, ⟨28530,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19879,.truncation 4⟩, ⟨25041,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31634,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨9799,.truncation 5⟩, ⟨22037,.truncation 3⟩, ⟨22986,.neighbor⟩, ⟨28141,.truncation 1⟩, ⟨28530,.neighbor⟩, ⟨29191,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19878,.truncation 4⟩, ⟨25041,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32434,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9650,.truncation 5⟩, ⟨22036,.truncation 3⟩, ⟨22986,.neighbor⟩, ⟨28141,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19878,.truncation 4⟩, ⟨25041,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33234,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22009,.truncation 3⟩, ⟨22010,.neighbor⟩, ⟨22014,.truncation 3⟩, ⟨22016,.neighbor⟩, ⟨22017,.truncation 3⟩, ⟨22986,.neighbor⟩, ⟨28141,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1288

private def plans : List Plan := [⟨Stage1287.overrides,Stage1287.pieces⟩, ⟨Stage1288.overrides,Stage1288.pieces⟩]

def packed := Rebate800OrdinaryBoundary1288.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3100 (ordinaryHeadBands% 3100,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1286 Rebate800OrdinaryScanReads1284To1286.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1286<headSlot k) (high : headSlot k≤1288) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1287 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1288 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1287=3100 by decide +kernel] at lower
  rw [show firstHeadScore 1288=3104 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3100≤k := lower.trans starts
  have beforeEnd : k<3112 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1286 1288
    Rebate800OrdinaryScanReads1284To1286.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1286To1288

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1256To1288

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1256 1288 Rebate800OrdinaryBoundary1256.packed Rebate800OrdinaryBoundary1288.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1256To1258.block).append Rebate800OrdinaryScanReads1258To1260.block).append Rebate800OrdinaryScanReads1260To1262.block).append Rebate800OrdinaryScanReads1262To1264.block).append Rebate800OrdinaryScanReads1264To1266.block).append Rebate800OrdinaryScanReads1266To1268.block).append Rebate800OrdinaryScanReads1268To1270.block).append Rebate800OrdinaryScanReads1270To1272.block).append Rebate800OrdinaryScanReads1272To1274.block).append Rebate800OrdinaryScanReads1274To1276.block).append Rebate800OrdinaryScanReads1276To1278.block).append Rebate800OrdinaryScanReads1278To1280.block).append Rebate800OrdinaryScanReads1280To1282.block).append Rebate800OrdinaryScanReads1282To1284.block).append Rebate800OrdinaryScanReads1284To1286.block).append Rebate800OrdinaryScanReads1286To1288.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1256To1288
