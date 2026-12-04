import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary774
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary806

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads774To776

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage775

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22977,.truncation 4⟩, ⟨27775,.truncation 2⟩, ⟨31563,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25400,.truncation 3⟩, ⟨29988,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22967,.truncation 4⟩, ⟨27219,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32363,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25097,.truncation 3⟩, ⟨25099,.neighbor⟩, ⟨25100,.truncation 3⟩, ⟨25400,.neighbor⟩, ⟨29593,.truncation 1⟩, ⟨29988,.neighbor⟩, ⟨30150,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22958,.truncation 4⟩, ⟨27219,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33163,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25094,.truncation 3⟩, ⟨25095,.neighbor⟩, ⟨25096,.truncation 3⟩, ⟨25099,.neighbor⟩, ⟨25100,.truncation 3⟩, ⟨25400,.neighbor⟩, ⟨29593,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22948,.truncation 4⟩, ⟨27219,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33963,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25071,.truncation 3⟩, ⟨25072,.neighbor⟩, ⟨25073,.truncation 3⟩, ⟨25400,.neighbor⟩, ⟨29593,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage775

namespace Stage776

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22972,.truncation 4⟩, ⟨27773,.truncation 2⟩, ⟨31562,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25397,.truncation 3⟩, ⟨29986,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22961,.truncation 4⟩, ⟨27216,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32362,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25092,.truncation 3⟩, ⟨25093,.neighbor⟩, ⟨25094,.truncation 3⟩, ⟨25397,.neighbor⟩, ⟨29591,.truncation 1⟩, ⟨29986,.neighbor⟩, ⟨30148,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22951,.truncation 4⟩, ⟨27216,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33162,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25091,.truncation 3⟩, ⟨25397,.neighbor⟩, ⟨29591,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22941,.truncation 4⟩, ⟨27216,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33962,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25069,.truncation 3⟩, ⟨25397,.neighbor⟩, ⟨29591,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage776

private def plans : List Plan := [⟨Stage775.overrides,Stage775.pieces⟩, ⟨Stage776.overrides,Stage776.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 776 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2375 (ordinaryHeadBands% 2375,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 774 Rebate800OrdinaryBoundary774.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 774<headSlot k) (high : headSlot k≤776) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 775 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 776 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 775=2375 by decide +kernel] at lower
  rw [show firstHeadScore 776=2376 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2375≤k := lower.trans starts
  have beforeEnd : k<2384 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 774 776
    Rebate800OrdinaryBoundary774.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads774To776

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads776To778

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage777

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22958,.truncation 4⟩, ⟨27771,.truncation 2⟩, ⟨31561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25394,.truncation 3⟩, ⟨29984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22946,.truncation 4⟩, ⟨27213,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25086,.truncation 3⟩, ⟨25087,.neighbor⟩, ⟨25091,.truncation 3⟩, ⟨25394,.neighbor⟩, ⟨29589,.truncation 1⟩, ⟨29984,.neighbor⟩, ⟨30147,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22934,.truncation 4⟩, ⟨27213,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25086,.truncation 3⟩, ⟨25088,.neighbor⟩, ⟨25091,.truncation 3⟩, ⟨25394,.neighbor⟩, ⟨29589,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22922,.truncation 4⟩, ⟨27213,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25067,.truncation 3⟩, ⟨25394,.neighbor⟩, ⟨29589,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage777

namespace Stage778

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22968,.truncation 4⟩, ⟨27768,.truncation 2⟩, ⟨31560,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25390,.truncation 3⟩, ⟨29982,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22959,.truncation 4⟩, ⟨27210,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32360,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25086,.truncation 3⟩, ⟨25088,.neighbor⟩, ⟨25090,.truncation 3⟩, ⟨25390,.neighbor⟩, ⟨29587,.truncation 1⟩, ⟨29982,.neighbor⟩, ⟨30145,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22950,.truncation 4⟩, ⟨27210,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33160,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25086,.truncation 3⟩, ⟨25088,.neighbor⟩, ⟨25089,.truncation 3⟩, ⟨25390,.neighbor⟩, ⟨29587,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22940,.truncation 4⟩, ⟨27210,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33960,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25061,.truncation 3⟩, ⟨25062,.neighbor⟩, ⟨25063,.truncation 3⟩, ⟨25390,.neighbor⟩, ⟨29587,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage778

private def plans : List Plan := [⟨Stage777.overrides,Stage777.pieces⟩, ⟨Stage778.overrides,Stage778.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 778 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2377 (ordinaryHeadBands% 2377,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 776 Rebate800OrdinaryScanReads774To776.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 776<headSlot k) (high : headSlot k≤778) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 777 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 778 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 777=2377 by decide +kernel] at lower
  rw [show firstHeadScore 778=2378 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2377≤k := lower.trans starts
  have beforeEnd : k<2386 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 776 778
    Rebate800OrdinaryScanReads774To776.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads776To778

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads778To780

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage779

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22967,.truncation 4⟩, ⟨27766,.truncation 2⟩, ⟨31559,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25387,.truncation 3⟩, ⟨29980,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22958,.truncation 4⟩, ⟨27207,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32359,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25080,.truncation 3⟩, ⟨25081,.neighbor⟩, ⟨25086,.truncation 3⟩, ⟨25387,.neighbor⟩, ⟨29585,.truncation 1⟩, ⟨29980,.neighbor⟩, ⟨30144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22949,.truncation 4⟩, ⟨27207,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33159,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25080,.truncation 3⟩, ⟨25081,.neighbor⟩, ⟨25082,.truncation 3⟩, ⟨25083,.neighbor⟩, ⟨25084,.truncation 3⟩, ⟨25085,.neighbor⟩, ⟨25086,.truncation 3⟩, ⟨25387,.neighbor⟩, ⟨29585,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22941,.truncation 4⟩, ⟨27207,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33959,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25055,.truncation 3⟩, ⟨25056,.neighbor⟩, ⟨25058,.truncation 3⟩, ⟨25387,.neighbor⟩, ⟨29585,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage779

namespace Stage780

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22955,.truncation 4⟩, ⟨27763,.truncation 2⟩, ⟨31558,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25383,.truncation 3⟩, ⟨29978,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22945,.truncation 4⟩, ⟨27204,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32358,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25078,.truncation 3⟩, ⟨25079,.neighbor⟩, ⟨25080,.truncation 3⟩, ⟨25383,.neighbor⟩, ⟨29583,.truncation 1⟩, ⟨29978,.neighbor⟩, ⟨30142,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22935,.truncation 4⟩, ⟨27204,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33158,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25078,.truncation 3⟩, ⟨25079,.neighbor⟩, ⟨25080,.truncation 3⟩, ⟨25383,.neighbor⟩, ⟨29583,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22925,.truncation 4⟩, ⟨27204,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33958,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25049,.truncation 3⟩, ⟨25050,.neighbor⟩, ⟨25051,.truncation 3⟩, ⟨25053,.neighbor⟩, ⟨25054,.truncation 3⟩, ⟨25383,.neighbor⟩, ⟨29583,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage780

private def plans : List Plan := [⟨Stage779.overrides,Stage779.pieces⟩, ⟨Stage780.overrides,Stage780.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 780 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2379 (ordinaryHeadBands% 2379,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 778 Rebate800OrdinaryScanReads776To778.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 778<headSlot k) (high : headSlot k≤780) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 779 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 780 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 779=2379 by decide +kernel] at lower
  rw [show firstHeadScore 780=2380 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2379≤k := lower.trans starts
  have beforeEnd : k<2388 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 778 780
    Rebate800OrdinaryScanReads776To778.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads778To780

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads780To782

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage781

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22941,.truncation 4⟩, ⟨27761,.truncation 2⟩, ⟨31557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25380,.truncation 3⟩, ⟨29976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22929,.truncation 4⟩, ⟨27201,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25074,.truncation 3⟩, ⟨25075,.neighbor⟩, ⟨25078,.truncation 3⟩, ⟨25380,.neighbor⟩, ⟨29581,.truncation 1⟩, ⟨29976,.neighbor⟩, ⟨30141,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22917,.truncation 4⟩, ⟨27201,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25074,.truncation 3⟩, ⟨25076,.neighbor⟩, ⟨25078,.truncation 3⟩, ⟨25380,.neighbor⟩, ⟨29581,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22905,.truncation 4⟩, ⟨27201,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25048,.truncation 3⟩, ⟨25380,.neighbor⟩, ⟨29581,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage781

namespace Stage782

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22946,.truncation 4⟩, ⟨27758,.truncation 2⟩, ⟨31556,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25377,.truncation 3⟩, ⟨29974,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22936,.truncation 4⟩, ⟨27198,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32356,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25070,.truncation 3⟩, ⟨25072,.neighbor⟩, ⟨25073,.truncation 3⟩, ⟨25377,.neighbor⟩, ⟨29579,.truncation 1⟩, ⟨29974,.neighbor⟩, ⟨30140,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22926,.truncation 4⟩, ⟨27198,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33156,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25070,.truncation 3⟩, ⟨25377,.neighbor⟩, ⟨29579,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22916,.truncation 4⟩, ⟨27198,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33956,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25045,.truncation 3⟩, ⟨25377,.neighbor⟩, ⟨29579,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage782

private def plans : List Plan := [⟨Stage781.overrides,Stage781.pieces⟩, ⟨Stage782.overrides,Stage782.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 782 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2381 (ordinaryHeadBands% 2381,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 780 Rebate800OrdinaryScanReads778To780.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 780<headSlot k) (high : headSlot k≤782) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 781 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 782 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 781=2381 by decide +kernel] at lower
  rw [show firstHeadScore 782=2382 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2381≤k := lower.trans starts
  have beforeEnd : k<2390 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 780 782
    Rebate800OrdinaryScanReads778To780.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads780To782

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads782To784

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage783

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22925,.truncation 4⟩, ⟨27756,.truncation 2⟩, ⟨31555,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25373,.truncation 3⟩, ⟨29972,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22912,.truncation 4⟩, ⟨27195,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32355,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25069,.truncation 3⟩, ⟨25373,.neighbor⟩, ⟨29577,.truncation 1⟩, ⟨29972,.neighbor⟩, ⟨30139,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22899,.truncation 4⟩, ⟨27195,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33155,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25067,.truncation 3⟩, ⟨25373,.neighbor⟩, ⟨29577,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22886,.truncation 4⟩, ⟨27195,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33955,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25042,.truncation 3⟩, ⟨25373,.neighbor⟩, ⟨29577,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage783

namespace Stage784

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22932,.truncation 4⟩, ⟨27754,.truncation 2⟩, ⟨31554,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25370,.truncation 3⟩, ⟨29970,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22920,.truncation 4⟩, ⟨27192,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32354,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25067,.truncation 3⟩, ⟨25370,.neighbor⟩, ⟨29575,.truncation 1⟩, ⟨29970,.neighbor⟩, ⟨30137,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22909,.truncation 4⟩, ⟨27192,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33154,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25067,.truncation 3⟩, ⟨25370,.neighbor⟩, ⟨29575,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22898,.truncation 4⟩, ⟨27192,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33954,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25040,.truncation 3⟩, ⟨25041,.neighbor⟩, ⟨25042,.truncation 3⟩, ⟨25370,.neighbor⟩, ⟨29575,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage784

private def plans : List Plan := [⟨Stage783.overrides,Stage783.pieces⟩, ⟨Stage784.overrides,Stage784.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 784 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2383 (ordinaryHeadBands% 2383,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 782 Rebate800OrdinaryScanReads780To782.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 782<headSlot k) (high : headSlot k≤784) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 783 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 784 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 783=2383 by decide +kernel] at lower
  rw [show firstHeadScore 784=2384 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2383≤k := lower.trans starts
  have beforeEnd : k<2392 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 782 784
    Rebate800OrdinaryScanReads780To782.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads782To784

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads784To786

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage785

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22917,.truncation 4⟩, ⟨27752,.truncation 2⟩, ⟨31553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25367,.truncation 3⟩, ⟨29968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22904,.truncation 4⟩, ⟨27189,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25063,.truncation 3⟩, ⟨25064,.neighbor⟩, ⟨25067,.truncation 3⟩, ⟨25367,.neighbor⟩, ⟨29573,.truncation 1⟩, ⟨29968,.neighbor⟩, ⟨30136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22891,.truncation 4⟩, ⟨27189,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25061,.truncation 3⟩, ⟨25062,.neighbor⟩, ⟨25063,.truncation 3⟩, ⟨25367,.neighbor⟩, ⟨29573,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22879,.truncation 4⟩, ⟨27189,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25039,.truncation 3⟩, ⟨25367,.neighbor⟩, ⟨29573,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage785

namespace Stage786

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22927,.truncation 4⟩, ⟨27750,.truncation 2⟩, ⟨31552,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25364,.truncation 3⟩, ⟨29966,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22916,.truncation 4⟩, ⟨27186,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32352,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25055,.truncation 3⟩, ⟨25056,.neighbor⟩, ⟨25059,.truncation 3⟩, ⟨25060,.neighbor⟩, ⟨25061,.truncation 3⟩, ⟨25364,.neighbor⟩, ⟨29571,.truncation 1⟩, ⟨29966,.neighbor⟩, ⟨30135,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22906,.truncation 4⟩, ⟨27186,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33152,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25055,.truncation 3⟩, ⟨25056,.neighbor⟩, ⟨25058,.truncation 3⟩, ⟨25060,.neighbor⟩, ⟨25061,.truncation 3⟩, ⟨25364,.neighbor⟩, ⟨29571,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22896,.truncation 4⟩, ⟨27186,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33952,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25028,.truncation 3⟩, ⟨25029,.neighbor⟩, ⟨25032,.truncation 3⟩, ⟨25364,.neighbor⟩, ⟨29571,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage786

private def plans : List Plan := [⟨Stage785.overrides,Stage785.pieces⟩, ⟨Stage786.overrides,Stage786.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 786 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2385 (ordinaryHeadBands% 2385,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 784 Rebate800OrdinaryScanReads782To784.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 784<headSlot k) (high : headSlot k≤786) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 785 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 786 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 785=2385 by decide +kernel] at lower
  rw [show firstHeadScore 786=2386 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2385≤k := lower.trans starts
  have beforeEnd : k<2394 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 784 786
    Rebate800OrdinaryScanReads782To784.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads784To786

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads786To788

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage787

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22925,.truncation 4⟩, ⟨27747,.truncation 2⟩, ⟨31551,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25360,.truncation 3⟩, ⟨29964,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22915,.truncation 4⟩, ⟨27183,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32351,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25052,.truncation 3⟩, ⟨25053,.neighbor⟩, ⟨25055,.truncation 3⟩, ⟨25057,.neighbor⟩, ⟨25058,.truncation 3⟩, ⟨25360,.neighbor⟩, ⟨29569,.truncation 1⟩, ⟨29964,.neighbor⟩, ⟨30133,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22905,.truncation 4⟩, ⟨27183,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33151,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25051,.truncation 3⟩, ⟨25053,.neighbor⟩, ⟨25055,.truncation 3⟩, ⟨25360,.neighbor⟩, ⟨29569,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22895,.truncation 4⟩, ⟨27183,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33951,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25023,.truncation 3⟩, ⟨25024,.neighbor⟩, ⟨25027,.truncation 3⟩, ⟨25030,.neighbor⟩, ⟨25031,.truncation 3⟩, ⟨25360,.neighbor⟩, ⟨29569,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage787

namespace Stage788

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22917,.truncation 4⟩, ⟨27745,.truncation 2⟩, ⟨31550,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25357,.truncation 3⟩, ⟨29962,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22906,.truncation 4⟩, ⟨27180,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32350,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25049,.truncation 3⟩, ⟨25050,.neighbor⟩, ⟨25051,.truncation 3⟩, ⟨25053,.neighbor⟩, ⟨25054,.truncation 3⟩, ⟨25357,.neighbor⟩, ⟨29567,.truncation 1⟩, ⟨29962,.neighbor⟩, ⟨30132,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22896,.truncation 4⟩, ⟨27180,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33150,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25048,.truncation 3⟩, ⟨25050,.neighbor⟩, ⟨25051,.truncation 3⟩, ⟨25357,.neighbor⟩, ⟨29567,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22886,.truncation 4⟩, ⟨27180,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33950,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25023,.truncation 3⟩, ⟨25025,.neighbor⟩, ⟨25026,.truncation 3⟩, ⟨25357,.neighbor⟩, ⟨29567,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage788

private def plans : List Plan := [⟨Stage787.overrides,Stage787.pieces⟩, ⟨Stage788.overrides,Stage788.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 788 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2387 (ordinaryHeadBands% 2387,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 786 Rebate800OrdinaryScanReads784To786.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 786<headSlot k) (high : headSlot k≤788) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 787 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 788 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 787=2387 by decide +kernel] at lower
  rw [show firstHeadScore 788=2388 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2387≤k := lower.trans starts
  have beforeEnd : k<2396 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 786 788
    Rebate800OrdinaryScanReads784To786.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads786To788

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads788To790

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage789

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22911,.truncation 4⟩, ⟨27742,.truncation 2⟩, ⟨31549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25353,.truncation 3⟩, ⟨29960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22900,.truncation 4⟩, ⟨27177,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25045,.truncation 3⟩, ⟨25046,.neighbor⟩, ⟨25048,.truncation 3⟩, ⟨25353,.neighbor⟩, ⟨29565,.truncation 1⟩, ⟨29960,.neighbor⟩, ⟨30131,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22889,.truncation 4⟩, ⟨27177,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25045,.truncation 3⟩, ⟨25046,.neighbor⟩, ⟨25048,.truncation 3⟩, ⟨25353,.neighbor⟩, ⟨29565,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22879,.truncation 4⟩, ⟨27177,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25023,.truncation 3⟩, ⟨25353,.neighbor⟩, ⟨29565,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage789

namespace Stage790

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22907,.truncation 4⟩, ⟨27740,.truncation 2⟩, ⟨31548,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25350,.truncation 3⟩, ⟨29958,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22896,.truncation 4⟩, ⟨27174,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32348,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25045,.truncation 3⟩, ⟨25350,.neighbor⟩, ⟨29563,.truncation 1⟩, ⟨29958,.neighbor⟩, ⟨30129,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22885,.truncation 4⟩, ⟨27174,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33148,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25042,.truncation 3⟩, ⟨25350,.neighbor⟩, ⟨29563,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22874,.truncation 4⟩, ⟨27174,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33948,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25020,.truncation 3⟩, ⟨25021,.neighbor⟩, ⟨25022,.truncation 3⟩, ⟨25350,.neighbor⟩, ⟨29563,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage790

private def plans : List Plan := [⟨Stage789.overrides,Stage789.pieces⟩, ⟨Stage790.overrides,Stage790.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 790 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2389 (ordinaryHeadBands% 2389,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 788 Rebate800OrdinaryScanReads786To788.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 788<headSlot k) (high : headSlot k≤790) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 789 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 790 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 789=2389 by decide +kernel] at lower
  rw [show firstHeadScore 790=2390 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2389≤k := lower.trans starts
  have beforeEnd : k<2398 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 788 790
    Rebate800OrdinaryScanReads786To788.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads788To790

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads790To792

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage791

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22910,.truncation 4⟩, ⟨27737,.truncation 2⟩, ⟨31547,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25347,.truncation 3⟩, ⟨29956,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22901,.truncation 4⟩, ⟨27171,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32347,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25042,.truncation 3⟩, ⟨25347,.neighbor⟩, ⟨29561,.truncation 1⟩, ⟨29956,.neighbor⟩, ⟨30128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22891,.truncation 4⟩, ⟨27171,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33147,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25040,.truncation 3⟩, ⟨25041,.neighbor⟩, ⟨25042,.truncation 3⟩, ⟨25347,.neighbor⟩, ⟨29561,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22882,.truncation 4⟩, ⟨27171,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33947,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25015,.truncation 3⟩, ⟨25346,.neighbor⟩, ⟨29561,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage791

namespace Stage792

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22894,.truncation 4⟩, ⟨27735,.truncation 2⟩, ⟨31546,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25343,.truncation 3⟩, ⟨29954,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22882,.truncation 4⟩, ⟨27168,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32346,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25039,.truncation 3⟩, ⟨25041,.neighbor⟩, ⟨25042,.truncation 3⟩, ⟨25343,.neighbor⟩, ⟨29559,.truncation 1⟩, ⟨29954,.neighbor⟩, ⟨30126,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22871,.truncation 4⟩, ⟨27168,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33146,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25039,.truncation 3⟩, ⟨25343,.neighbor⟩, ⟨29559,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22860,.truncation 4⟩, ⟨27168,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33946,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25011,.truncation 3⟩, ⟨25012,.neighbor⟩, ⟨25014,.truncation 3⟩, ⟨25343,.neighbor⟩, ⟨29559,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage792

private def plans : List Plan := [⟨Stage791.overrides,Stage791.pieces⟩, ⟨Stage792.overrides,Stage792.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 792 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2391 (ordinaryHeadBands% 2391,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 790 Rebate800OrdinaryScanReads788To790.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 790<headSlot k) (high : headSlot k≤792) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 791 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 792 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 791=2391 by decide +kernel] at lower
  rw [show firstHeadScore 792=2392 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2391≤k := lower.trans starts
  have beforeEnd : k<2400 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 790 792
    Rebate800OrdinaryScanReads788To790.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads790To792

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads792To794

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage793

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22900,.truncation 4⟩, ⟨27733,.truncation 2⟩, ⟨31545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25340,.truncation 3⟩, ⟨29952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22890,.truncation 4⟩, ⟨27165,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25028,.truncation 3⟩, ⟨25029,.neighbor⟩, ⟨25032,.truncation 3⟩, ⟨25034,.neighbor⟩, ⟨25035,.truncation 3⟩, ⟨25340,.neighbor⟩, ⟨29557,.truncation 1⟩, ⟨29952,.neighbor⟩, ⟨30125,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22880,.truncation 4⟩, ⟨27165,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25028,.truncation 3⟩, ⟨25029,.neighbor⟩, ⟨25032,.truncation 3⟩, ⟨25340,.neighbor⟩, ⟨29557,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22871,.truncation 4⟩, ⟨27165,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25008,.truncation 3⟩, ⟨25340,.neighbor⟩, ⟨29557,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage793

namespace Stage794

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22882,.truncation 4⟩, ⟨27730,.truncation 2⟩, ⟨31544,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25336,.truncation 3⟩, ⟨29950,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22870,.truncation 4⟩, ⟨27162,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32344,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25027,.truncation 3⟩, ⟨25030,.neighbor⟩, ⟨25031,.truncation 3⟩, ⟨25336,.neighbor⟩, ⟨29555,.truncation 1⟩, ⟨29950,.neighbor⟩, ⟨30124,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22858,.truncation 4⟩, ⟨27162,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33144,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25023,.truncation 3⟩, ⟨25024,.neighbor⟩, ⟨25027,.truncation 3⟩, ⟨25030,.neighbor⟩, ⟨25031,.truncation 3⟩, ⟨25336,.neighbor⟩, ⟨29555,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22846,.truncation 4⟩, ⟨27162,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33944,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25004,.truncation 3⟩, ⟨25005,.neighbor⟩, ⟨25007,.truncation 3⟩, ⟨25336,.neighbor⟩, ⟨29555,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage794

private def plans : List Plan := [⟨Stage793.overrides,Stage793.pieces⟩, ⟨Stage794.overrides,Stage794.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 794 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2393 (ordinaryHeadBands% 2393,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 792 Rebate800OrdinaryScanReads790To792.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 792<headSlot k) (high : headSlot k≤794) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 793 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 794 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 793=2393 by decide +kernel] at lower
  rw [show firstHeadScore 794=2394 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2393≤k := lower.trans starts
  have beforeEnd : k<2402 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 792 794
    Rebate800OrdinaryScanReads790To792.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads792To794

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads794To796

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage795

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22877,.truncation 4⟩, ⟨27728,.truncation 2⟩, ⟨31543,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25333,.truncation 3⟩, ⟨29948,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22865,.truncation 4⟩, ⟨27160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32343,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25023,.truncation 3⟩, ⟨25024,.neighbor⟩, ⟨25027,.truncation 3⟩, ⟨25333,.neighbor⟩, ⟨29554,.truncation 1⟩, ⟨29948,.neighbor⟩, ⟨30122,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22853,.truncation 4⟩, ⟨27160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33143,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25023,.truncation 3⟩, ⟨25025,.neighbor⟩, ⟨25026,.truncation 3⟩, ⟨25333,.neighbor⟩, ⟨29554,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22841,.truncation 4⟩, ⟨27160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33943,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25003,.truncation 3⟩, ⟨25333,.neighbor⟩, ⟨29554,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage795

namespace Stage796

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22893,.truncation 4⟩, ⟨27726,.truncation 2⟩, ⟨31542,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25330,.truncation 3⟩, ⟨29946,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22885,.truncation 4⟩, ⟨27157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32342,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25023,.truncation 3⟩, ⟨25330,.neighbor⟩, ⟨29551,.truncation 1⟩, ⟨29946,.neighbor⟩, ⟨30121,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22876,.truncation 4⟩, ⟨27157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33142,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25020,.truncation 3⟩, ⟨25021,.neighbor⟩, ⟨25023,.truncation 3⟩, ⟨25330,.neighbor⟩, ⟨29551,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22868,.truncation 4⟩, ⟨27157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33942,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24999,.truncation 3⟩, ⟨25000,.neighbor⟩, ⟨25001,.truncation 3⟩, ⟨25330,.neighbor⟩, ⟨29551,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage796

private def plans : List Plan := [⟨Stage795.overrides,Stage795.pieces⟩, ⟨Stage796.overrides,Stage796.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 796 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2395 (ordinaryHeadBands% 2395,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 794 Rebate800OrdinaryScanReads792To794.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 794<headSlot k) (high : headSlot k≤796) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 795 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 796 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 795=2395 by decide +kernel] at lower
  rw [show firstHeadScore 796=2396 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2395≤k := lower.trans starts
  have beforeEnd : k<2404 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 794 796
    Rebate800OrdinaryScanReads792To794.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads794To796

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads796To798

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage797

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22887,.truncation 4⟩, ⟨27723,.truncation 2⟩, ⟨31541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25326,.truncation 3⟩, ⟨29944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22878,.truncation 4⟩, ⟨27153,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25020,.truncation 3⟩, ⟨25021,.neighbor⟩, ⟨25022,.truncation 3⟩, ⟨25326,.neighbor⟩, ⟨29549,.truncation 1⟩, ⟨29944,.neighbor⟩, ⟨30120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22869,.truncation 4⟩, ⟨27153,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25018,.truncation 3⟩, ⟨25021,.neighbor⟩, ⟨25022,.truncation 3⟩, ⟨25326,.neighbor⟩, ⟨29549,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22860,.truncation 4⟩, ⟨27153,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24996,.truncation 3⟩, ⟨24997,.neighbor⟩, ⟨24999,.truncation 3⟩, ⟨25326,.neighbor⟩, ⟨29549,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage797

namespace Stage798

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22880,.truncation 4⟩, ⟨27721,.truncation 2⟩, ⟨31540,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25323,.truncation 3⟩, ⟨29942,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22871,.truncation 4⟩, ⟨27150,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32340,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25015,.truncation 3⟩, ⟨25323,.neighbor⟩, ⟨29547,.truncation 1⟩, ⟨29942,.neighbor⟩, ⟨30118,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22862,.truncation 4⟩, ⟨27150,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33140,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25015,.truncation 3⟩, ⟨25323,.neighbor⟩, ⟨29547,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22852,.truncation 4⟩, ⟨27150,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33940,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24991,.truncation 3⟩, ⟨25323,.neighbor⟩, ⟨29547,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage798

private def plans : List Plan := [⟨Stage797.overrides,Stage797.pieces⟩, ⟨Stage798.overrides,Stage798.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 798 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2397 (ordinaryHeadBands% 2397,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 796 Rebate800OrdinaryScanReads794To796.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 796<headSlot k) (high : headSlot k≤798) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 797 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 798 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 797=2397 by decide +kernel] at lower
  rw [show firstHeadScore 798=2398 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2397≤k := lower.trans starts
  have beforeEnd : k<2406 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 796 798
    Rebate800OrdinaryScanReads794To796.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads796To798

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads798To800

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage799

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22853,.truncation 4⟩, ⟨27719,.truncation 2⟩, ⟨31539,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25320,.truncation 3⟩, ⟨29940,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22839,.truncation 4⟩, ⟨27147,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32339,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25015,.truncation 3⟩, ⟨25320,.neighbor⟩, ⟨29545,.truncation 1⟩, ⟨29940,.neighbor⟩, ⟨30117,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22825,.truncation 4⟩, ⟨27147,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33139,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25011,.truncation 3⟩, ⟨25012,.neighbor⟩, ⟨25013,.truncation 3⟩, ⟨25320,.neighbor⟩, ⟨29545,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22812,.truncation 4⟩, ⟨27147,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33939,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24987,.truncation 3⟩, ⟨24988,.neighbor⟩, ⟨24989,.truncation 3⟩, ⟨24990,.neighbor⟩, ⟨24991,.truncation 3⟩, ⟨25320,.neighbor⟩, ⟨29545,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage799

namespace Stage800

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22866,.truncation 4⟩, ⟨27716,.truncation 2⟩, ⟨31538,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25316,.truncation 3⟩, ⟨29938,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22856,.truncation 4⟩, ⟨27144,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32338,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25008,.truncation 3⟩, ⟨25009,.neighbor⟩, ⟨25010,.truncation 3⟩, ⟨25012,.neighbor⟩, ⟨25013,.truncation 3⟩, ⟨25316,.neighbor⟩, ⟨29543,.truncation 1⟩, ⟨29938,.neighbor⟩, ⟨30116,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22846,.truncation 4⟩, ⟨27144,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33138,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25008,.truncation 3⟩, ⟨25316,.neighbor⟩, ⟨29543,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22835,.truncation 4⟩, ⟨27144,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33938,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24987,.truncation 3⟩, ⟨25316,.neighbor⟩, ⟨29543,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage800

private def plans : List Plan := [⟨Stage799.overrides,Stage799.pieces⟩, ⟨Stage800.overrides,Stage800.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 800 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2399 (ordinaryHeadBands% 2399,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 798 Rebate800OrdinaryScanReads796To798.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 798<headSlot k) (high : headSlot k≤800) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 799 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 800 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 799=2399 by decide +kernel] at lower
  rw [show firstHeadScore 800=2400 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2399≤k := lower.trans starts
  have beforeEnd : k<2408 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 798 800
    Rebate800OrdinaryScanReads796To798.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads798To800

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads800To802

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage801

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22867,.truncation 4⟩, ⟨27714,.truncation 2⟩, ⟨31537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25313,.truncation 3⟩, ⟨29936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22857,.truncation 4⟩, ⟨27141,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25004,.truncation 3⟩, ⟨25005,.neighbor⟩, ⟨25007,.truncation 3⟩, ⟨25313,.neighbor⟩, ⟨29541,.truncation 1⟩, ⟨29936,.neighbor⟩, ⟨30114,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22848,.truncation 4⟩, ⟨27141,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25004,.truncation 3⟩, ⟨25005,.neighbor⟩, ⟨25007,.truncation 3⟩, ⟨25313,.neighbor⟩, ⟨29541,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22839,.truncation 4⟩, ⟨27141,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24980,.truncation 3⟩, ⟨24981,.neighbor⟩, ⟨24984,.truncation 3⟩, ⟨25313,.neighbor⟩, ⟨29541,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage801

namespace Stage802

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22858,.truncation 4⟩, ⟨27712,.truncation 2⟩, ⟨31536,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25310,.truncation 3⟩, ⟨29934,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22848,.truncation 4⟩, ⟨27138,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32336,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25003,.truncation 3⟩, ⟨25310,.neighbor⟩, ⟨29539,.truncation 1⟩, ⟨29934,.neighbor⟩, ⟨30113,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22837,.truncation 4⟩, ⟨27138,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33136,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25003,.truncation 3⟩, ⟨25310,.neighbor⟩, ⟨29539,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22827,.truncation 4⟩, ⟨27138,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33936,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24979,.truncation 3⟩, ⟨24982,.neighbor⟩, ⟨24983,.truncation 3⟩, ⟨25310,.neighbor⟩, ⟨29539,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage802

private def plans : List Plan := [⟨Stage801.overrides,Stage801.pieces⟩, ⟨Stage802.overrides,Stage802.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 802 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2401 (ordinaryHeadBands% 2401,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 800 Rebate800OrdinaryScanReads798To800.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 800<headSlot k) (high : headSlot k≤802) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 801 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 802 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 801=2401 by decide +kernel] at lower
  rw [show firstHeadScore 802=2402 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2401≤k := lower.trans starts
  have beforeEnd : k<2410 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 800 802
    Rebate800OrdinaryScanReads798To800.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads800To802

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads802To804

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage803

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22834,.truncation 4⟩, ⟨27709,.truncation 2⟩, ⟨31535,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25306,.truncation 3⟩, ⟨29932,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22820,.truncation 4⟩, ⟨27135,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32335,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25002,.truncation 3⟩, ⟨25306,.neighbor⟩, ⟨29538,.truncation 1⟩, ⟨29932,.neighbor⟩, ⟨30112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22806,.truncation 4⟩, ⟨27135,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33135,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24999,.truncation 3⟩, ⟨25000,.neighbor⟩, ⟨25001,.truncation 3⟩, ⟨25306,.neighbor⟩, ⟨29538,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22792,.truncation 4⟩, ⟨27135,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33935,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24979,.truncation 3⟩, ⟨25306,.neighbor⟩, ⟨29538,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage803

namespace Stage804

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22849,.truncation 4⟩, ⟨27707,.truncation 2⟩, ⟨31534,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25303,.truncation 3⟩, ⟨29930,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22839,.truncation 4⟩, ⟨27133,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32334,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24996,.truncation 3⟩, ⟨24997,.neighbor⟩, ⟨24999,.truncation 3⟩, ⟨25303,.neighbor⟩, ⟨29536,.truncation 1⟩, ⟨29930,.neighbor⟩, ⟨30110,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22829,.truncation 4⟩, ⟨27133,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33134,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24996,.truncation 3⟩, ⟨24997,.neighbor⟩, ⟨24999,.truncation 3⟩, ⟨25303,.neighbor⟩, ⟨29536,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22818,.truncation 4⟩, ⟨27133,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33934,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24972,.truncation 3⟩, ⟨24974,.neighbor⟩, ⟨24975,.truncation 3⟩, ⟨25303,.neighbor⟩, ⟨29536,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage804

private def plans : List Plan := [⟨Stage803.overrides,Stage803.pieces⟩, ⟨Stage804.overrides,Stage804.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 804 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2403 (ordinaryHeadBands% 2403,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 802 Rebate800OrdinaryScanReads800To802.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 802<headSlot k) (high : headSlot k≤804) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 803 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 804 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 803=2403 by decide +kernel] at lower
  rw [show firstHeadScore 804=2404 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2403≤k := lower.trans starts
  have beforeEnd : k<2412 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 802 804
    Rebate800OrdinaryScanReads800To802.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads802To804

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads804To806

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage805

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22835,.truncation 4⟩, ⟨27705,.truncation 2⟩, ⟨31533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25300,.truncation 3⟩, ⟨29928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22823,.truncation 4⟩, ⟨27130,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24994,.truncation 3⟩, ⟨24995,.neighbor⟩, ⟨24996,.truncation 3⟩, ⟨24998,.neighbor⟩, ⟨24999,.truncation 3⟩, ⟨25300,.neighbor⟩, ⟨29534,.truncation 1⟩, ⟨29928,.neighbor⟩, ⟨30109,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22811,.truncation 4⟩, ⟨27130,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24992,.truncation 3⟩, ⟨24993,.neighbor⟩, ⟨24994,.truncation 3⟩, ⟨24995,.neighbor⟩, ⟨24996,.truncation 3⟩, ⟨25300,.neighbor⟩, ⟨29534,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22799,.truncation 4⟩, ⟨27130,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24969,.truncation 3⟩, ⟨24970,.neighbor⟩, ⟨24971,.truncation 3⟩, ⟨24974,.neighbor⟩, ⟨24975,.truncation 3⟩, ⟨25300,.neighbor⟩, ⟨29534,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage805

namespace Stage806

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22832,.truncation 4⟩, ⟨27702,.truncation 2⟩, ⟨31532,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25296,.truncation 3⟩, ⟨29926,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22820,.truncation 4⟩, ⟨27127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32332,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24991,.truncation 3⟩, ⟨25296,.neighbor⟩, ⟨29532,.truncation 1⟩, ⟨29926,.neighbor⟩, ⟨30108,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22808,.truncation 4⟩, ⟨27127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33132,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24987,.truncation 3⟩, ⟨24988,.neighbor⟩, ⟨24991,.truncation 3⟩, ⟨25296,.neighbor⟩, ⟨29532,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22796,.truncation 4⟩, ⟨27127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33932,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24968,.truncation 3⟩, ⟨24970,.neighbor⟩, ⟨24971,.truncation 3⟩, ⟨25296,.neighbor⟩, ⟨29532,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage806

private def plans : List Plan := [⟨Stage805.overrides,Stage805.pieces⟩, ⟨Stage806.overrides,Stage806.pieces⟩]

def packed := Rebate800OrdinaryBoundary806.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2405 (ordinaryHeadBands% 2405,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 804 Rebate800OrdinaryScanReads802To804.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 804<headSlot k) (high : headSlot k≤806) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 805 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 806 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 805=2405 by decide +kernel] at lower
  rw [show firstHeadScore 806=2406 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2405≤k := lower.trans starts
  have beforeEnd : k<2414 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 804 806
    Rebate800OrdinaryScanReads802To804.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads804To806

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch774To806

theorem certified : Rebate800StageReads.CertifiedBlock 25000 774 806 Rebate800OrdinaryBoundary774.packed Rebate800OrdinaryBoundary806.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads774To776.block).append Rebate800OrdinaryScanReads776To778.block).append Rebate800OrdinaryScanReads778To780.block).append Rebate800OrdinaryScanReads780To782.block).append Rebate800OrdinaryScanReads782To784.block).append Rebate800OrdinaryScanReads784To786.block).append Rebate800OrdinaryScanReads786To788.block).append Rebate800OrdinaryScanReads788To790.block).append Rebate800OrdinaryScanReads790To792.block).append Rebate800OrdinaryScanReads792To794.block).append Rebate800OrdinaryScanReads794To796.block).append Rebate800OrdinaryScanReads796To798.block).append Rebate800OrdinaryScanReads798To800.block).append Rebate800OrdinaryScanReads800To802.block).append Rebate800OrdinaryScanReads802To804.block).append Rebate800OrdinaryScanReads804To806.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch774To806
