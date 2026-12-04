import OppermannP2.Analytic.AdaptiveD9WidePairReplay
import OppermannP2.Analytic.AdaptiveD9VariableOrders
import OppermannP2.Analytic.AdaptiveD9TailCheckpoints
import OppermannP2.Analytic.AdaptivePairProfileTables
import OppermannP2.Analytic.AdaptivePairError

/-! Continue the ordinary pair lanes from their saved cutoff-248 stations. -/

namespace OppermannP2.WideD9PairBanks

open Finset LegendreP2
open LegendreP2.DyadicRosserSchedule (widePacket packet)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open LegendreP2.BlockSieve (V V_pos)
open AdaptiveD9VariableOrders.Pair (width mask orders masksCorrect)
open AdaptiveD9WidePairReplay (coefficient errorKind)
open AdaptivePackedAdvance (advance packSeed_get)
open AdaptivePackedStep (Output)
open HalfTable.Packed (Rows read)
open AdaptivePairError (cut)

noncomputable section

structure Lane (penalty : Bool) (kind : ℕ → Output) (input : Rows) where
  words : ℕ → Rows
  checked : ∀ {p : ℕ}, 62 ≤ p → p ≤ 69 →
    advance width (mask penalty) coefficient kind 0 (cut p) input = some (words p)

abbrev profileKind (_ : ℕ) : Output := .profile
abbrev errorSeed := AdaptivePackedFirstError.seed
abbrev ordinarySeed := AdaptivePairProfiles.input

theorem prefix_check {penalty : Bool} {kind oldKind : ℕ → Output} {input terminal : Rows}
    (same : ∀ v ≤ 248, kind v = oldKind v)
    (source : advance width (AdaptivePairOrders.mask penalty) AdaptiveProfileSeeds.ordinaryCoefficients
      oldKind 0 248 input = some terminal) :
    advance width (mask penalty) coefficient kind 0 248 input = some terminal := by
  refine (AdaptiveD9WidePairReplay.advance_agrees input ?_).trans source
  intro v _ hi
  change v ≤ 248 at hi
  refine ⟨AdaptiveD9VariableOrders.Pair.old_mask penalty hi, ?_, same v hi⟩
  rw [coefficient,widePacket,ite_eq_left hi]
  rfl

theorem error_prefix {penalty : Bool} {terminal : Rows}
    (source : advance width (AdaptivePairOrders.mask penalty) AdaptivePackedFirstError.coefficient
      AdaptivePackedFirstError.outputKind 0 248 errorSeed = some terminal) :
    advance width (mask penalty) coefficient errorKind 0 248 errorSeed = some terminal := by
  apply prefix_check _ source
  intro v hi
  simp only [errorKind,widePacket,ite_eq_left hi,AdaptivePackedFirstError.outputKind]

theorem brackets (root : ThetaRoot) (penalty : Bool) {p : ℕ} (lo : 62 ≤ p) (hi : p ≤ 69) :
    AdaptiveSupport.Brackets (HalfTable.quarterPrefix (cut p)) (AdaptiveReplay.rows (orders penalty) (cut p)) := by
  have ok := AdaptiveD9WidePairReplay.brackets root (orders penalty) (v:=cut p) (show 4*(p+1) ≤ 280 by omega)
  rwa [AdaptiveReplay.prefix_eq_primesBelow (by unfold cut; omega : 4 < cut p)] at ok

theorem lower_harmonic (theta : Theta4) (root : ThetaRoot) {penalty : Bool}
    (lane : Lane penalty errorKind errorSeed) {p j : ℕ} (lo : 62 ≤ p) (hi : p ≤ 69) (fit : j < width) :
    AdaptiveBracket.direction false * (AdaptiveSupport.harmonic (AdaptiveReplay.rows (orders penalty) (cut p) false j) -
      V (HalfTable.quarterPrefix (cut p))) ≤ V (HalfTable.quarterPrefix (cut p)) *
        AdaptiveWords.profileValue (read (lane.words p) false j ⌈/⌉ 32) := by
  have initial : ∀ sign i, i < width → read errorSeed sign i = AdaptiveD9WidePairReplay.error (orders penalty) 0 sign i := by
    intro sign i _
    cases sign <;> simp [errorSeed,AdaptivePackedFirstError.seed,HalfTable.Packed.read,HalfTable.Packed.lane,
      AdaptiveD9WidePairReplay.error,LegendreP2.FiniteSieve.SimdWords.digit]
  have eq := AdaptiveD9WidePairReplay.error_readout (lane.checked lo hi) initial
    (fun v after pace sign choice _ inner => masksCorrect penalty after
      (show v ≤ 280 by change v ≤ 0+4*(p+1) at pace; omega) inner sign choice) false j fit
  simp only [Nat.zero_add] at eq
  have bound := AdaptiveD9WidePairReplay.error_sound theta root (orders penalty) (v:=cut p)
    (show 4*(p+1) ≤ 280 by omega) false j
  rw [AdaptiveReplay.prefix_eq_primesBelow (by unfold cut; omega : 4 < cut p), ←eq] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (AdaptiveWords.error_to_profile _)
    (V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem seeds_packed : ∀ k : Fin 15,
    (AdaptivePackedAdvance.packSeed width (AdaptiveProfileSeeds.ordinary (k.val+1))).isSome = true := by
  decide +kernel

theorem ordinary_support (theta : Theta4) (root : ThetaRoot) {penalty : Bool} {k : ℕ}
    (lane : Lane penalty profileKind (ordinarySeed k)) {p j : ℕ}
    (lo : 62 ≤ p) (hi : p ≤ 69) (klo : 1 ≤ k) (khi : k ≤ 15) (fit : j < width) :
    AdaptiveSupport.profileWeight (fun q => (q:ℝ)⁻¹) (DeficitSupport.slackPrice 0 k) j
      (AdaptiveReplay.rows (orders penalty) (cut p) false j) ≤
    AdaptiveWords.profileValue (read (lane.words p) false j) := by
  have ok := seeds_packed ⟨k-1,by omega⟩
  simp only [Nat.sub_add_cancel klo] at ok
  obtain ⟨seed,packed⟩ := Option.isSome_iff_exists.mp ok
  have initial : ∀ sign i, i < width → read (ordinarySeed k) sign i =
      AdaptiveProfiles.profile (orders penalty) coefficient (AdaptiveProfileSeeds.ordinary k) 0 sign i := by
    intro sign i inside
    simpa only [ordinarySeed,AdaptivePairProfiles.input,packed,Option.getD_some,AdaptiveProfiles.profile] using
      packSeed_get packed sign inside
  have eq := AdaptivePackedAdvance.profile_sound (lane.checked lo hi) initial
    (fun v after pace sign choice _ inner => masksCorrect penalty after
      (show v ≤ 280 by change v ≤ 0+4*(p+1) at pace; omega) inner sign choice) false j fit
  simp only [Nat.zero_add] at eq
  rw [eq]
  exact AdaptiveD9WidePairReplay.ordinary_support theta root (orders penalty) k
    (show 4*(p+1) ≤ 280 by omega) false j

end
end OppermannP2.WideD9PairBanks
