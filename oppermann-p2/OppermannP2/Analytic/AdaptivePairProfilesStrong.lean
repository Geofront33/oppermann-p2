import OppermannP2.Analytic.AdaptivePairProfiles
import OppermannP2.Analytic.AdaptiveStrongMoments

/-! Four full-deficit profile replays used in the selected D9 pair boxes. -/

namespace OppermannP2.AdaptivePairProfilesStrong

open Lean Elab Command
open AdaptivePairOrders (mask width orders masksCorrect)
open AdaptiveProfileSeeds (deficit deficitCoefficients rate)
open AdaptivePairProfiles (outputKind)
open AdaptivePackedAdvance (packSeed packSeed_get)
open HalfTable.Packed (Rows read)

def coefficients : AdaptiveProfiles.Coefficients := fun v i =>
  AdaptiveCoefficients.weighted (LegendreP2.DyadicRosserSchedule.packet v) (AdaptiveStrongMoments.fastMass v) i

theorem coefficients_eq : coefficients = deficitCoefficients true := by
  funext v i
  simp only [coefficients, deficitCoefficients, AdaptiveStrongMoments.fastMass_eq]

def input (k : ℕ) : Rows := (packSeed width (deficit true k)).getD (0,0)

elab "checkPairStrong% " penalty:term "," k:num : command => do
  elabCommand (← `(checkAdaptivePacked% 625, 248, 4, (mask $penalty),
    coefficients, outputKind, (input $k)))

set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

private theorem seeds_checked : ∀ k : Fin 2, (packSeed width (deficit true (k.val+1))).isSome = true := by
  decide +kernel

theorem support {penalty : Bool} {k v j : ℕ} {w : Rows}
    (root : ExplicitPrimeEstimates.ThetaRoot) (klo : 1 ≤ k) (khi : k ≤ 2) (hi : v ≤ 248)
    (checked : AdaptivePackedAdvance.advance width (mask penalty) coefficients outputKind
      0 v (input k) = some w) (b : Bool) (fit : j < width) :
    AdaptiveSupport.profileWeight (AdaptiveMoments.weight true) (DeficitSupport.slackPrice (rate true) k) j
      (AdaptiveReplay.rows (orders penalty) v b j) ≤ AdaptiveWords.profileValue (read w b j) := by
  have ok := seeds_checked ⟨k-1, by omega⟩
  simp only [Nat.sub_add_cancel klo] at ok
  obtain ⟨seed, hs⟩ := Option.isSome_iff_exists.mp ok
  have initial : ∀ b i, i < width →
      read (input k) b i = AdaptiveProfiles.profile (orders penalty) coefficients (deficit true k) 0 b i := by
    intro b i inside
    simpa only [input, hs, Option.getD_some, AdaptiveProfiles.profile] using packSeed_get hs b inside
  have h := AdaptivePackedAdvance.profile_sound checked initial
    (fun _ start top sign order _ hfit => masksCorrect penalty start (by omega) hfit sign order) b j fit
  rw [Nat.zero_add, coefficients_eq] at h
  rw [h]
  exact AdaptiveProfileSeeds.deficit_profile root (orders penalty) true k hi b j

namespace PlainSlack01
checkPairStrong% false, 1
end PlainSlack01

namespace PlainSlack02
checkPairStrong% false, 2
end PlainSlack02

namespace PenaltySlack01
checkPairStrong% true, 1
end PenaltySlack01

namespace PenaltySlack02
checkPairStrong% true, 2
end PenaltySlack02

end OppermannP2.AdaptivePairProfilesStrong
