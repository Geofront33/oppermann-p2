import OppermannP2.Analytic.AdaptivePackedWideErrorData
import OppermannP2.Analytic.AdaptivePackedFirstError

namespace OppermannP2.AdaptivePackedWideError

open AdaptivePackedWidePlan (orders masksCorrect)
open HalfTable.Packed (read)
open HalfTable (quarterPrefix)
open LegendreP2.BlockSieve (V)
open LegendreP2.FiniteSieve.SimdWords (digit)

theorem agrees (b : Bool) {j : ℕ} (inside : j < 833) :
    read row190 b j = AdaptiveReplay.error orders 190 b j := by
  have initial : ∀ sign i, i < 833 →
      read AdaptivePackedFirstError.seed sign i = AdaptiveReplay.error orders 0 sign i := by
    intro sign i _
    cases sign <;> simp [HalfTable.Packed.read, HalfTable.Packed.lane, AdaptivePackedFirstError.seed,
      AdaptiveReplay.error, digit]
  exact AdaptivePackedAdvance.error_sound replay_checked initial
    (fun _ lo hi sign order _ fit => masksCorrect lo hi fit sign order) b j inside

theorem error_word : AdaptiveReplay.error orders 190 true 832 = 2100030912619 := by
  rw [← agrees true (by decide : 832 < 833)]
  decide +kernel

theorem rounded_error_word : AdaptiveReplay.error orders 190 true 832 ⌈/⌉ 32 = 65625966020 := by
  rw [error_word]
  decide +kernel

set_option maxRecDepth 4096 in
/-- Read a signed cofactor error for any lane in the wide replay. -/
theorem harmonic_of_lane (root : ExplicitPrimeEstimates.ThetaRoot) (b : Bool) {j : ℕ} (inside : j < 833) :
    AdaptiveBracket.direction b * (AdaptiveSupport.harmonic (AdaptiveReplay.rows orders 190 b j) -
      V (quarterPrefix 190)) ≤ V (quarterPrefix 190) *
        AdaptiveWords.profileValue (read row190 b j ⌈/⌉ 32) := by
  apply AdaptivePackedFirstError.signed_harmonic_of_word root orders b (j := j)
  rw [agrees b inside]

/-- The second marked block's checked relative harmonic error. -/
theorem harmonic (root : ExplicitPrimeEstimates.ThetaRoot) :
    AdaptiveSupport.harmonic (AdaptiveReplay.rows orders 190 true 832) - V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * AdaptiveWords.profileValue 65625966020 :=
  AdaptivePackedFirstError.harmonic_of_word root orders rounded_error_word

end OppermannP2.AdaptivePackedWideError
