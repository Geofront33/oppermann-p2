import OppermannP2.Analytic.AdaptivePackedErrorData

namespace OppermannP2.AdaptivePackedFirstError

open AdaptivePackedPlan (orders masksCorrect)
open AdaptiveReplay (Orders)
open HalfTable.Packed (read)
open HalfTable (quarterPrefix mem_quarterPrefix)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.BlockSieve (V V_pos)

/-- The packed endpoints give the scalar error in every represented lane. -/
theorem agrees (b : Bool) {j : ℕ} (inside : j < 829) :
    read row190 b j = AdaptiveReplay.error orders 190 b j := by
  have initial : ∀ sign i, i < 829 → read seed sign i = AdaptiveReplay.error orders 0 sign i := by
    intro sign i _
    cases sign <;> simp [HalfTable.Packed.read, HalfTable.Packed.lane, seed, AdaptiveReplay.error, digit]
  exact AdaptivePackedAdvance.error_sound replay_checked initial
    (fun v lo hi sign order i hi' => masksCorrect lo hi hi' sign order) b j inside

theorem error_word : AdaptiveReplay.error orders 190 true 828 = 2213311173029 := by
  rw [← agrees true (by decide : 828 < 829)]
  decide +kernel

theorem rounded_error_word : AdaptiveReplay.error orders 190 true 828 ⌈/⌉ 32 = 69165974158 := by
  rw [error_word]
  decide +kernel

theorem signed_harmonic_of_word (root : ExplicitPrimeEstimates.ThetaRoot) (choices : Orders)
    (b : Bool) {j word : ℕ} (checked : AdaptiveReplay.error choices 190 b j ⌈/⌉ 32 = word) :
    AdaptiveBracket.direction b * (AdaptiveSupport.harmonic (AdaptiveReplay.rows choices 190 b j) -
      V (quarterPrefix 190)) ≤
      V (quarterPrefix 190) * AdaptiveWords.profileValue word := by
  have raw := AdaptiveReplay.error_sound root choices (by decide : 190 ≤ 248) b j
  have rounded := AdaptiveWords.error_to_profile (AdaptiveReplay.error choices 190 b j)
  rw [checked] at rounded
  have cutoff : AdaptiveReplay.primePrefix 190 = quarterPrefix 190 :=
    AdaptiveReplay.prefix_eq_primesBelow (by decide)
  rw [cutoff] at raw
  have volumePos : 0 < V (quarterPrefix 190) := V_pos (fun _ hp => (mem_quarterPrefix.mp hp).1)
  exact raw.trans (mul_le_mul_of_nonneg_left rounded volumePos.le)

theorem harmonic_of_word (root : ExplicitPrimeEstimates.ThetaRoot) (choices : Orders) {j word : ℕ}
    (checked : AdaptiveReplay.error choices 190 true j ⌈/⌉ 32 = word) :
    AdaptiveSupport.harmonic (AdaptiveReplay.rows choices 190 true j) -
      V (quarterPrefix 190) ≤ V (quarterPrefix 190) * AdaptiveWords.profileValue word := by
  simpa only [show AdaptiveBracket.direction true = 1 by rfl, one_mul] using
    signed_harmonic_of_word root choices true checked

set_option maxRecDepth 4096 in
/-- Relative error at the cofactor scale for every column in the replay. -/
theorem harmonic_of_lane (root : ExplicitPrimeEstimates.ThetaRoot) {j : ℕ} (inside : j < 829) :
    AdaptiveSupport.harmonic (AdaptiveReplay.rows orders 190 true j) -
      V (quarterPrefix 190) ≤
      V (quarterPrefix 190) *
        AdaptiveWords.profileValue (read row190 true j ⌈/⌉ 32) := by
  apply harmonic_of_word root orders (j := j)
  rw [agrees true inside]

/-- Relative error at the scale used by the first marked cofactor bound. -/
theorem harmonic (root : ExplicitPrimeEstimates.ThetaRoot) :
    AdaptiveSupport.harmonic (AdaptiveReplay.rows orders 190 true 828) -
      V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * AdaptiveWords.profileValue 69165974158 := by
  have inside : 828 < 829 := by decide
  have result := harmonic_of_lane root inside
  rwa [agrees true inside, rounded_error_word] at result

end OppermannP2.AdaptivePackedFirstError
