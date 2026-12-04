import OppermannP2.Analytic.AdaptivePairProfiles
import OppermannP2.Analytic.AdaptiveHalfMoments

/-! The half-deficit profile used by the selected penalty-16 pair boxes. -/

namespace OppermannP2.AdaptivePairProfilesHalf

open AdaptivePairOrders (mask width orders masksCorrect)
open AdaptiveProfileSeeds (deficit deficitCoefficients rate)
open AdaptivePairProfiles (outputKind)
open AdaptivePackedAdvance (packSeed packSeed_get)
open HalfTable.Packed (Rows read)

def coefficients : AdaptiveProfiles.Coefficients := fun v i =>
  AdaptiveCoefficients.weighted (LegendreP2.DyadicRosserSchedule.packet v) (AdaptiveHalfMoments.fastMass v) i

theorem coefficients_eq : coefficients = deficitCoefficients false := by
  funext v i
  simp only [coefficients, deficitCoefficients, AdaptiveHalfMoments.fastMass_eq]

def input : Rows := (packSeed width (deficit false 3)).getD (0,0)

set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

private theorem seed_checked : (packSeed width (deficit false 3)).isSome = true := by decide +kernel

theorem support {v j : ℕ} {w : Rows} (root : ExplicitPrimeEstimates.ThetaRoot) (hi : v ≤ 248)
    (checked : AdaptivePackedAdvance.advance width (mask true) coefficients outputKind
      0 v input = some w) (b : Bool) (fit : j < width) :
    AdaptiveSupport.profileWeight (AdaptiveMoments.weight false) (DeficitSupport.slackPrice (rate false) 3) j
      (AdaptiveReplay.rows (orders true) v b j) ≤ AdaptiveWords.profileValue (read w b j) := by
  obtain ⟨seed, hs⟩ := Option.isSome_iff_exists.mp seed_checked
  have initial : ∀ b i, i < width →
      read input b i = AdaptiveProfiles.profile (orders true) coefficients (deficit false 3) 0 b i := by
    intro b i inside
    simpa only [input, hs, Option.getD_some, AdaptiveProfiles.profile] using packSeed_get hs b inside
  have h := AdaptivePackedAdvance.profile_sound checked initial
    (fun _ start top sign order _ hfit => masksCorrect true start (by omega) hfit sign order) b j fit
  rw [Nat.zero_add, coefficients_eq] at h
  rw [h]
  exact AdaptiveProfileSeeds.deficit_profile root (orders true) false 3 hi b j

checkAdaptivePacked% 625, 248, 4, (mask true), coefficients, outputKind, input

end OppermannP2.AdaptivePairProfilesHalf
