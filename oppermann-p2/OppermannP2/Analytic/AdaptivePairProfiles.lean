import OppermannP2.Analytic.AdaptivePairOrders
import OppermannP2.Analytic.AdaptivePackedCheckpoint
import OppermannP2.Analytic.AdaptiveProfileSeeds

/-! The ordinary support replay for the analytic D9 pair axis. -/

namespace OppermannP2.AdaptivePairProfiles

open Lean Elab Command
open AdaptivePackedAdvance (packSeed packSeed_get)
open AdaptivePairOrders (width mask orders masksCorrect)
open AdaptiveProfileSeeds (ordinary ordinaryCoefficients)
open AdaptivePackedStep (Output)
open HalfTable.Packed (Rows read)

def input (k : ℕ) : Rows := (packSeed width (ordinary k)).getD (0,0)
def outputKind (_ : ℕ) : Output := .profile

elab "checkPairSupport% " penalty:term "," k:num : command => do
  elabCommand (← `(checkAdaptivePacked% 625, 248, 4,
    (mask $penalty), ordinaryCoefficients, outputKind, (input $k)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
set_option exponentiation.threshold 10000000 in
private theorem seeds_checked : ∀ k : Fin 15, (packSeed width (ordinary (k.val+1))).isSome = true := by
  decide +kernel

theorem support {penalty : Bool} {k v j : ℕ} {w : Rows}
    (root : ExplicitPrimeEstimates.ThetaRoot) (klo : 1 ≤ k) (khi : k ≤ 15) (hi : v ≤ 248)
    (checked : AdaptivePackedAdvance.advance width (mask penalty) ordinaryCoefficients outputKind
      0 v (input k) = some w) (b : Bool) (fit : j < width) :
    AdaptiveSupport.profileWeight (fun q => (q:ℝ)⁻¹) (DeficitSupport.slackPrice 0 k) j
      (AdaptiveReplay.rows (orders penalty) v b j) ≤ AdaptiveWords.profileValue (read w b j) := by
  have ok := seeds_checked ⟨k-1, by omega⟩
  simp only [Nat.sub_add_cancel klo] at ok
  obtain ⟨seed, hs⟩ := Option.isSome_iff_exists.mp ok
  have initial : ∀ b i, i < width →
      read (input k) b i = AdaptiveProfiles.profile (orders penalty) ordinaryCoefficients (ordinary k) 0 b i := by
    intro b i inside
    simpa only [input, hs, Option.getD_some, AdaptiveProfiles.profile] using packSeed_get hs b inside
  have h := AdaptivePackedAdvance.profile_sound checked initial
    (fun _ start top b o _ hfit => masksCorrect penalty start (by omega) hfit b o) b j fit
  rw [Nat.zero_add] at h
  rw [h]
  exact AdaptiveProfileSeeds.ordinary_profile root (orders penalty) k hi b j

end OppermannP2.AdaptivePairProfiles
