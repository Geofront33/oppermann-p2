import OppermannP2.Analytic.AdaptivePackedCheckpoint
import OppermannP2.Analytic.AdaptivePackedWidePlan
import OppermannP2.Analytic.AdaptiveStrongMoments
import OppermannP2.Analytic.AdaptiveProfileSeeds

/-! Full-deficit support at slack two across all first-row levels. -/
namespace OppermannP2.AdaptivePackedWideDeficit

open HalfTable.Packed (Rows)
open AdaptivePackedWidePlan (mask)

def coefficients : AdaptiveProfiles.Coefficients := fun v i =>
  AdaptiveCoefficients.weighted (LegendreP2.DyadicRosserSchedule.packet v) (AdaptiveStrongMoments.fastMass v) i

theorem coefficients_eq : coefficients = AdaptiveProfileSeeds.deficitCoefficients true := by
  funext v i
  simp only [coefficients,AdaptiveProfileSeeds.deficitCoefficients,AdaptiveStrongMoments.fastMass_eq]

def input : Rows := (AdaptivePackedAdvance.packSeed 833 (AdaptiveProfileSeeds.deficit true 2)).getD (0,0)
def outputKind (_ : ℕ) : AdaptivePackedStep.Output := .profile

set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000
checkAdaptivePacked% 833, 190, 8, (mask 833), coefficients, outputKind, input

end OppermannP2.AdaptivePackedWideDeficit
