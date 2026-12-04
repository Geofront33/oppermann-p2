import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1216
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedExtendedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1217

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1216To1217

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1217

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21102,.truncation 4⟩, ⟨26742,.truncation 2⟩, ⟨31118,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12017,.truncation 5⟩, ⟨23923,.truncation 3⟩, ⟨29098,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21102,.truncation 4⟩, ⟨25894,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31918,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11872,.truncation 5⟩, ⟨23588,.truncation 3⟩, ⟨23589,.neighbor⟩, ⟨23591,.truncation 3⟩, ⟨23593,.neighbor⟩, ⟨23594,.truncation 3⟩, ⟨23923,.neighbor⟩, ⟨28710,.truncation 1⟩, ⟨29098,.neighbor⟩, ⟨29560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21101,.truncation 4⟩, ⟨25894,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32718,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11752,.truncation 5⟩, ⟨23578,.truncation 3⟩, ⟨23581,.neighbor⟩, ⟨23582,.truncation 3⟩, ⟨23584,.neighbor⟩, ⟨23585,.truncation 3⟩, ⟨23589,.neighbor⟩, ⟨23590,.truncation 3⟩, ⟨23593,.neighbor⟩, ⟨23594,.truncation 3⟩, ⟨23923,.neighbor⟩, ⟨28710,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21100,.truncation 4⟩, ⟨25894,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33518,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨11657,.truncation 5⟩, ⟨23498,.truncation 3⟩, ⟨23499,.neighbor⟩, ⟨23501,.truncation 3⟩, ⟨23502,.neighbor⟩, ⟨23505,.truncation 3⟩, ⟨23923,.neighbor⟩, ⟨28710,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1217

private def plans : List Plan := [⟨Stage1217.overrides,Stage1217.pieces⟩]

def packed := Rebate800OrdinaryBoundary1217.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2820 (ordinaryHeadBands% 2820,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsMixed reads 1216 Rebate800OrdinaryBoundary1216.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1216<headSlot k) (high : headSlot k≤1217) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1217 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1217 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1217=2820 by decide +kernel] at lower
  rw [show firstHeadScore 1217=2820 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2820≤k := lower.trans starts
  have beforeEnd : k<2828 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1216 1217
    Rebate800OrdinaryBoundary1216.packed packed :=
  OrdinaryPackedRuns.certified_block_mixed checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1216To1217


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1216To1217

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1216 1217 Rebate800OrdinaryBoundary1216.packed Rebate800OrdinaryBoundary1217.packed :=
  Rebate800OrdinaryScanReads1216To1217.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1216To1217
