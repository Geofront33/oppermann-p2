import OppermannP2.Analytic.AdaptiveD9VariableOrders
import OppermannP2.Analytic.AdaptiveD9TailCheckpoints
import OppermannP2.Analytic.AdaptivePackedErrorData
import OppermannP2.Analytic.AdaptivePackedWideDeficit

/-! The complete directed marker lanes at each cutoff from 190 to 215. -/

namespace OppermannP2.VariableD9MarkerBanks

open Finset LegendreP2
open AdaptiveD9VariableOrders.Marker (width mask orders masksCorrect)
open AdaptivePackedAdvance (advance packSeed packSeed_get)
open AdaptivePackedStep (Output)
open HalfTable.Packed (Rows read)
open ExplicitPrimeEstimates (ThetaRoot)
open LegendreP2.BlockSieve (V V_pos)

def ordinarySeed (k : ℕ) : Rows := (packSeed width (AdaptiveProfileSeeds.ordinary k)).getD (0,0)
def strongSeed (K k : ℕ) : Rows := (packSeed K (AdaptiveProfileSeeds.deficit true k)).getD (0,0)

noncomputable section

structure Lane (K : ℕ) (coeff : AdaptiveProfiles.Coefficients) (kind : ℕ → Output) (input : Rows) where
  words : ℕ → Rows
  checked : ∀ {z : ℕ}, 190 ≤ z → z ≤ 215 →
    advance K (mask K) coeff kind 0 z input = some (words z)

abbrev errorCoefficients := AdaptivePackedFirstError.coefficient
abbrev errorKind := AdaptivePackedFirstError.outputKind
abbrev errorSeed := AdaptivePackedFirstError.seed
abbrev ordinaryCoefficients := AdaptiveProfileSeeds.ordinaryCoefficients
abbrev strongCoefficients := AdaptivePackedWideDeficit.coefficients
abbrev profileKind (_ : ℕ) : Output := .profile


set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem ordinary_packed : ∀ k : Fin 15, (packSeed width (AdaptiveProfileSeeds.ordinary (k.val+1))).isSome = true := by
  decide +kernel

private theorem ordinarySeed_sound {k j : ℕ} (lo : 1 ≤ k) (hi : k ≤ 15) (fit : j < width) (b : Bool) :
    read (ordinarySeed k) b j = AdaptiveProfileSeeds.ordinary k b j := by
  have initial := ordinary_packed ⟨k-1, by omega⟩
  simp only [Nat.sub_add_cancel lo] at initial
  obtain ⟨seed, packed⟩ := Option.isSome_iff_exists.mp initial
  simpa only [ordinarySeed, packed, Option.getD_some] using packSeed_get packed b fit

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem strong_packed :
    (packSeed width (AdaptiveProfileSeeds.deficit true 2)).isSome = true ∧
    (packSeed 509 (AdaptiveProfileSeeds.deficit true 3)).isSome = true := by
  decide +kernel

private theorem strongSeed_sound {K k j : ℕ}
    (packed : (packSeed K (AdaptiveProfileSeeds.deficit true k)).isSome = true) (fit : j < K) (b : Bool) :
    read (strongSeed K k) b j = AdaptiveProfileSeeds.deficit true k b j := by
  obtain ⟨seed, h⟩ := Option.isSome_iff_exists.mp packed
  simpa only [strongSeed, h, Option.getD_some] using packSeed_get h b fit

set_option exponentiation.threshold 10000 in
theorem harmonic (root : ThetaRoot)
    (lane : Lane width errorCoefficients errorKind errorSeed) {z j : ℕ}
    (lo : 190 ≤ z) (hi : z ≤ 215) (fit : j < width) (b : Bool) :
    AdaptiveBracket.direction b * (AdaptiveSupport.harmonic (AdaptiveReplay.rows orders z b j) -
      V (HalfTable.quarterPrefix z)) ≤ V (HalfTable.quarterPrefix z) *
        AdaptiveWords.profileValue (read (lane.words z) b j ⌈/⌉ 32) := by
  have initial : ∀ sign i, i < width → read errorSeed sign i = AdaptiveReplay.error orders 0 sign i := by
    intro sign i _
    cases sign <;> simp [errorSeed, AdaptivePackedFirstError.seed, HalfTable.Packed.read,
      HalfTable.Packed.lane, AdaptiveReplay.error, LegendreP2.FiniteSieve.SimdWords.digit]
  have eq := AdaptivePackedAdvance.error_sound (lane.checked lo hi) initial
    (fun v after pace sign choice _ inside => masksCorrect after (show v ≤ 215 by omega) inside sign choice) b j fit
  simp only [Nat.zero_add] at eq
  have bound := AdaptiveReplay.error_sound root orders (v:=z) (by omega) b j
  rw [AdaptiveReplay.prefix_eq_primesBelow (by omega : 4 < z), ←eq] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (AdaptiveWords.error_to_profile _)
    (V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le)

theorem brackets (root : ThetaRoot) {z : ℕ} (lo : 190 ≤ z) (hi : z ≤ 215) :
    AdaptiveSupport.Brackets (HalfTable.quarterPrefix z) (AdaptiveReplay.rows orders z) := by
  have ok := AdaptiveReplay.brackets root orders (v:=z) (by omega)
  rwa [AdaptiveReplay.prefix_eq_primesBelow (by omega : 4 < z)] at ok

theorem ordinary_support (root : ThetaRoot) {k : ℕ}
    (lane : Lane width ordinaryCoefficients profileKind (ordinarySeed k)) {z j : ℕ}
    (zlo : 190 ≤ z) (zhi : z ≤ 215) (lo : 1 ≤ k) (hi : k ≤ 15) (fit : j < width) (b : Bool) :
    AdaptiveSupport.profileWeight (fun p => (p:ℝ)⁻¹) (DeficitSupport.slackPrice 0 k) j
      (AdaptiveReplay.rows orders z b j) ≤ AdaptiveWords.profileValue (read (lane.words z) b j) := by
  have source : ∀ b i, i < width →
      read (ordinarySeed k) b i = AdaptiveProfiles.profile orders ordinaryCoefficients (AdaptiveProfileSeeds.ordinary k) 0 b i :=
    fun b _ inside => ordinarySeed_sound lo hi inside b
  have eq := AdaptivePackedAdvance.profile_sound (lane.checked zlo zhi) source
    (fun v after pace sign choice _ inside => masksCorrect after (show v ≤ 215 by omega) inside sign choice) b j fit
  simp only [Nat.zero_add] at eq
  rw [eq]
  exact AdaptiveProfileSeeds.ordinary_profile root orders k (by omega) b j

private theorem strong_support (root : ThetaRoot) {K k : ℕ}
    (lane : Lane K strongCoefficients profileKind (strongSeed K k)) {z j : ℕ}
    (zlo : 190 ≤ z) (zhi : z ≤ 215)
    (packed : (packSeed K (AdaptiveProfileSeeds.deficit true k)).isSome = true) (fit : j < K) (b : Bool) :
    AdaptiveSupport.profileWeight (AdaptiveMoments.weight true)
      (DeficitSupport.slackPrice (AdaptiveProfileSeeds.rate true) k) j
      (AdaptiveReplay.rows orders z b j) ≤ AdaptiveWords.profileValue (read (lane.words z) b j) := by
  have source : ∀ b i, i < K →
      read (strongSeed K k) b i = AdaptiveProfiles.profile orders strongCoefficients (AdaptiveProfileSeeds.deficit true k) 0 b i :=
    fun b _ inside => strongSeed_sound packed inside b
  have eq := AdaptivePackedAdvance.profile_sound (lane.checked zlo zhi) source
    (fun v after pace sign choice _ inside => masksCorrect after (show v ≤ 215 by omega) inside sign choice) b j fit
  simp only [Nat.zero_add] at eq
  rw [eq, strongCoefficients, AdaptivePackedWideDeficit.coefficients_eq]
  exact AdaptiveProfileSeeds.deficit_profile root orders true k (by omega) b j

theorem strong2_support (root : ThetaRoot)
    (lane : Lane width strongCoefficients profileKind (strongSeed width 2)) {z j : ℕ}
    (lo : 190 ≤ z) (hi : z ≤ 215) (fit : j < width) (b : Bool) :
    AdaptiveSupport.profileWeight (AdaptiveMoments.weight true)
      (DeficitSupport.slackPrice (AdaptiveProfileSeeds.rate true) 2) j
      (AdaptiveReplay.rows orders z b j) ≤ AdaptiveWords.profileValue (read (lane.words z) b j) :=
  strong_support root lane lo hi strong_packed.1 fit b

theorem strong3_support (root : ThetaRoot)
    (lane : Lane 509 strongCoefficients profileKind (strongSeed 509 3)) {z j : ℕ}
    (lo : 190 ≤ z) (hi : z ≤ 215) (fit : j < 509) (b : Bool) :
    AdaptiveSupport.profileWeight (AdaptiveMoments.weight true)
      (DeficitSupport.slackPrice (AdaptiveProfileSeeds.rate true) 3) j
      (AdaptiveReplay.rows orders z b j) ≤ AdaptiveWords.profileValue (read (lane.words z) b j) :=
  strong_support root lane lo hi strong_packed.2 fit b

end
end OppermannP2.VariableD9MarkerBanks
