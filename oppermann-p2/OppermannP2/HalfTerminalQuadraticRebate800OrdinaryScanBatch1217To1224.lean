import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1217
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedExtendedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1224

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1217To1219

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1218

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21085,.truncation 4⟩, ⟨26733,.truncation 2⟩, ⟨31114,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11985,.truncation 5⟩, ⟨23910,.truncation 3⟩, ⟨29090,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21084,.truncation 4⟩, ⟨25882,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31914,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11839,.truncation 5⟩, ⟨23420,.truncation 3⟩, ⟨23421,.neighbor⟩, ⟨23422,.truncation 3⟩, ⟨23423,.neighbor⟩, ⟨23424,.truncation 3⟩, ⟨23425,.neighbor⟩, ⟨23428,.truncation 3⟩, ⟨23910,.neighbor⟩, ⟨28702,.truncation 1⟩, ⟨29090,.neighbor⟩, ⟨29555,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21084,.truncation 4⟩, ⟨25882,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32714,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11720,.truncation 5⟩, ⟨23415,.truncation 3⟩, ⟨23417,.neighbor⟩, ⟨23419,.truncation 3⟩, ⟨23427,.neighbor⟩, ⟨23428,.truncation 3⟩, ⟨23910,.neighbor⟩, ⟨28702,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21083,.truncation 4⟩, ⟨25882,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33514,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨11621,.truncation 5⟩, ⟨23308,.truncation 3⟩, ⟨23309,.neighbor⟩, ⟨23314,.truncation 3⟩, ⟨23318,.neighbor⟩, ⟨23319,.truncation 3⟩, ⟨23910,.neighbor⟩, ⟨28702,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1218

namespace Stage1219

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21068,.truncation 4⟩, ⟨26724,.truncation 2⟩, ⟨31110,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11952,.truncation 5⟩, ⟨23896,.truncation 3⟩, ⟨29082,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21067,.truncation 4⟩, ⟨25870,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31910,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11829,.truncation 5⟩, ⟨23255,.truncation 3⟩, ⟨23256,.neighbor⟩, ⟨23258,.truncation 3⟩, ⟨23896,.neighbor⟩, ⟨28694,.truncation 1⟩, ⟨29082,.neighbor⟩, ⟨29550,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21067,.truncation 4⟩, ⟨25870,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32710,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11707,.truncation 5⟩, ⟨23248,.truncation 3⟩, ⟨23249,.neighbor⟩, ⟨23250,.truncation 3⟩, ⟨23896,.neighbor⟩, ⟨28694,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21066,.truncation 4⟩, ⟨25870,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33510,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨11586,.truncation 5⟩, ⟨23131,.truncation 3⟩, ⟨23132,.neighbor⟩, ⟨23135,.truncation 3⟩, ⟨23137,.neighbor⟩, ⟨23139,.truncation 3⟩, ⟨23896,.neighbor⟩, ⟨28694,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1219

private def plans : List Plan := [⟨Stage1218.overrides,Stage1218.pieces⟩, ⟨Stage1219.overrides,Stage1219.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1219 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2824 (ordinaryHeadBands% 2824,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsMixed reads 1217 Rebate800OrdinaryBoundary1217.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1217<headSlot k) (high : headSlot k≤1219) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1218 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1219 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1218=2824 by decide +kernel] at lower
  rw [show firstHeadScore 1219=2828 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2824≤k := lower.trans starts
  have beforeEnd : k<2836 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1217 1219
    Rebate800OrdinaryBoundary1217.packed packed :=
  OrdinaryPackedRuns.certified_block_mixed checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1217To1219

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1219To1221

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1220

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21050,.truncation 4⟩, ⟨26715,.truncation 2⟩, ⟨31106,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11920,.truncation 5⟩, ⟨23883,.truncation 3⟩, ⟨29074,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21050,.truncation 4⟩, ⟨25858,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31906,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11795,.truncation 5⟩, ⟨23100,.truncation 3⟩, ⟨23103,.neighbor⟩, ⟨23104,.truncation 3⟩, ⟨23883,.neighbor⟩, ⟨28686,.truncation 1⟩, ⟨29074,.neighbor⟩, ⟨29544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21049,.truncation 4⟩, ⟨25858,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32706,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11672,.truncation 5⟩, ⟨23090,.truncation 3⟩, ⟨23091,.neighbor⟩, ⟨23092,.truncation 3⟩, ⟨23093,.neighbor⟩, ⟨23094,.truncation 3⟩, ⟨23096,.neighbor⟩, ⟨23097,.truncation 3⟩, ⟨23883,.neighbor⟩, ⟨28686,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21048,.truncation 4⟩, ⟨25858,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33506,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨11550,.truncation 5⟩, ⟨23076,.truncation 3⟩, ⟨23883,.neighbor⟩, ⟨28686,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1220

namespace Stage1221

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21033,.truncation 4⟩, ⟨26706,.truncation 2⟩, ⟨31102,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11908,.truncation 5⟩, ⟨23870,.truncation 3⟩, ⟨29066,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21033,.truncation 4⟩, ⟨25846,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31902,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11761,.truncation 5⟩, ⟨23075,.truncation 3⟩, ⟨23870,.neighbor⟩, ⟨28678,.truncation 1⟩, ⟨29066,.neighbor⟩, ⟨29539,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21032,.truncation 4⟩, ⟨25846,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32702,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11637,.truncation 5⟩, ⟨23075,.truncation 3⟩, ⟨23870,.neighbor⟩, ⟨28678,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21031,.truncation 4⟩, ⟨25846,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33502,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨11537,.truncation 5⟩, ⟨23060,.truncation 3⟩, ⟨23870,.neighbor⟩, ⟨28678,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1221

private def plans : List Plan := [⟨Stage1220.overrides,Stage1220.pieces⟩, ⟨Stage1221.overrides,Stage1221.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1221 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2832 (ordinaryHeadBands% 2832,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsMixed reads 1219 Rebate800OrdinaryScanReads1217To1219.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1219<headSlot k) (high : headSlot k≤1221) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1220 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1221 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1220=2832 by decide +kernel] at lower
  rw [show firstHeadScore 1221=2836 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2832≤k := lower.trans starts
  have beforeEnd : k<2844 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1219 1221
    Rebate800OrdinaryScanReads1217To1219.packed packed :=
  OrdinaryPackedRuns.certified_block_mixed checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1219To1221

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1221To1223

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1222

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21016,.truncation 4⟩, ⟨26696,.truncation 2⟩, ⟨31098,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11878,.truncation 5⟩, ⟨23857,.truncation 3⟩, ⟨29058,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21015,.truncation 4⟩, ⟨25834,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31898,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11728,.truncation 5⟩, ⟨23059,.truncation 3⟩, ⟨23857,.neighbor⟩, ⟨28670,.truncation 1⟩, ⟨29058,.neighbor⟩, ⟨29534,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21015,.truncation 4⟩, ⟨25834,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32698,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11602,.truncation 5⟩, ⟨23059,.truncation 3⟩, ⟨23857,.neighbor⟩, ⟨28670,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21014,.truncation 4⟩, ⟨25834,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33498,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨11501,.truncation 5⟩, ⟨23044,.truncation 3⟩, ⟨23857,.neighbor⟩, ⟨28670,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1222

namespace Stage1223

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20999,.truncation 4⟩, ⟨26687,.truncation 2⟩, ⟨31094,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11846,.truncation 5⟩, ⟨23844,.truncation 3⟩, ⟨29050,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20998,.truncation 4⟩, ⟨25822,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31894,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11694,.truncation 5⟩, ⟨23043,.truncation 3⟩, ⟨23844,.neighbor⟩, ⟨28662,.truncation 1⟩, ⟨29050,.neighbor⟩, ⟨29528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20998,.truncation 4⟩, ⟨25822,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32694,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11581,.truncation 5⟩, ⟨23043,.truncation 3⟩, ⟨23844,.neighbor⟩, ⟨28662,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20997,.truncation 4⟩, ⟨25822,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33494,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨11466,.truncation 5⟩, ⟨23028,.truncation 3⟩, ⟨23844,.neighbor⟩, ⟨28662,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1223

private def plans : List Plan := [⟨Stage1222.overrides,Stage1222.pieces⟩, ⟨Stage1223.overrides,Stage1223.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1223 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2840 (ordinaryHeadBands% 2840,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsMixed reads 1221 Rebate800OrdinaryScanReads1219To1221.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1221<headSlot k) (high : headSlot k≤1223) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1222 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1223 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1222=2840 by decide +kernel] at lower
  rw [show firstHeadScore 1223=2844 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2840≤k := lower.trans starts
  have beforeEnd : k<2852 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1221 1223
    Rebate800OrdinaryScanReads1219To1221.packed packed :=
  OrdinaryPackedRuns.certified_block_mixed checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1221To1223

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1223To1224

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1224

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20982,.truncation 4⟩, ⟨26678,.truncation 2⟩, ⟨31090,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11814,.truncation 5⟩, ⟨23830,.truncation 3⟩, ⟨29042,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20981,.truncation 4⟩, ⟨25809,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31890,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11669,.truncation 5⟩, ⟨23027,.truncation 3⟩, ⟨23830,.neighbor⟩, ⟨28653,.truncation 1⟩, ⟨29042,.neighbor⟩, ⟨29523,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20980,.truncation 4⟩, ⟨25809,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32690,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11557,.truncation 5⟩, ⟨23027,.truncation 3⟩, ⟨23830,.neighbor⟩, ⟨28653,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20980,.truncation 4⟩, ⟨25809,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33490,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨11433,.truncation 5⟩, ⟨23012,.truncation 3⟩, ⟨23830,.neighbor⟩, ⟨28653,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1224

private def plans : List Plan := [⟨Stage1224.overrides,Stage1224.pieces⟩]

def packed := Rebate800OrdinaryBoundary1224.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2848 (ordinaryHeadBands% 2848,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsMixed reads 1223 Rebate800OrdinaryScanReads1221To1223.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1223<headSlot k) (high : headSlot k≤1224) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1224 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1224 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1224=2848 by decide +kernel] at lower
  rw [show firstHeadScore 1224=2848 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2848≤k := lower.trans starts
  have beforeEnd : k<2856 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1223 1224
    Rebate800OrdinaryScanReads1221To1223.packed packed :=
  OrdinaryPackedRuns.certified_block_mixed checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1223To1224

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1217To1224

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1217 1224 Rebate800OrdinaryBoundary1217.packed Rebate800OrdinaryBoundary1224.packed :=
  (((Rebate800OrdinaryScanReads1217To1219.block).append Rebate800OrdinaryScanReads1219To1221.block).append Rebate800OrdinaryScanReads1221To1223.block).append Rebate800OrdinaryScanReads1223To1224.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1217To1224
