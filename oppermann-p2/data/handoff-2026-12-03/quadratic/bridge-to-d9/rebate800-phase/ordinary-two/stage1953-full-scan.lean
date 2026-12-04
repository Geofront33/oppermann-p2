import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1952
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1953

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1952To1953

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1953

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8311,.truncation 4⟩, ⟨18243,.truncation 2⟩, ⟨19851,.fallback⟩, ⟨28173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13278,.truncation 3⟩, ⟨23208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17064,.truncation 2⟩, ⟨18243,.neighbor⟩, ⟨19043,.truncation 2⟩, ⟨19851,.fallback⟩, ⟨28973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14078,.truncation 3⟩, ⟨22825,.truncation 1⟩, ⟨23208,.neighbor⟩, ⟨24008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19043,.neighbor⟩, ⟨19843,.truncation 2⟩, ⟨19851,.fallback⟩, ⟨29773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22825,.truncation 1⟩, ⟨24008,.neighbor⟩, ⟨24808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24808,.neighbor⟩, ⟨25608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18243,19851)]
  | 1, true => [(19043,19851)]
  | 2, true => [(19843,19851)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30577,31373)]
  | _ => []


end Stage1953

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1953.overrides,Stage1953.pieces⟩,Stage1953.quadraticRuns⟩,Stage1953.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1953.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5765 (ordinaryHeadBands% 5765,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1952 Rebate800OrdinaryBoundary1952.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1952<headSlot k) (high : headSlot k≤1953) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1953 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1953 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1953=5765 by decide +kernel] at lower
  rw [show firstHeadScore 1953=5765 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5765≤k := lower.trans starts
  have beforeEnd : k<5773 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1952 1953
    Rebate800OrdinaryBoundary1952.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1952To1953


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1952To1953

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1952 1953 Rebate800OrdinaryBoundary1952.packed Rebate800OrdinaryBoundary1953.packed :=
  Rebate800OrdinaryScanReads1952To1953.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1952To1953
