import OppermannP2.Analytic.ButheBitmapPsiBucket
import OppermannP2.Analytic.ButheWidePsiPilot

/-! A bucket certified by bit statistics and one logarithm. -/

namespace OppermannP2.ButheTransfer

open Chebyshev Real LegendreP2.CompletePrimes
open private basis basis_checked from OppermannP2.Analytic.ButheWidePsiPilot

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private abbrev origin : ℕ := 12007
private abbrev width : ℕ := 66
private abbrev stop : ℕ := origin + width

open Lean Elab Term in
elab "bitmapPsiPilotPrimes%" : term =>
  pure (toExpr (segmentPrimeMask origin width basis))

private def primeWords : ℕ := bitmapPsiPilotPrimes%

private theorem primeWords_checked : segmentPrimeMask origin width basis = primeWords := by
  decide +kernel

private theorem primeWords_correct : ∀ i ≤ width, primeWords.testBit i = true ↔ (origin + i).Prime := by
  rw [← primeWords_checked]
  apply segmentPrimeMask_spec (by decide) (by decide +kernel)
  intro p hp
  have tiny : p < 223607 := hp.trans_lt (by decide +kernel)
  have complete : p < limit := tiny.trans (by decide)
  rw [← basis_checked]
  simpa only [Nat.testBit_mod_two_pow, tiny, decide_true, Bool.true_and] using bits_spec complete

private theorem powerWords_correct : CorrectPowerMask origin width
    (powerMask origin width primeWords basis) := by
  rw [← primeWords_checked]
  exact segmentPowerMask_earlyBand (by decide) (by decide +kernel) (by decide) basis_checked

private theorem bucket_is_ordinary : ∀ n, widePsiPilotState.site < n → n ≤ stop →
    IsPrimePow n → n.Prime :=
  ordinary_of_equal_mask_slice (by decide +kernel) (by decide) powerWords_correct primeWords_correct
    (by decide +kernel)

/-- The slice contains seven primes with total offset 269 from the anchor 12008. -/
theorem bitmapPsiPilotStats : bitmapSliceStats primeWords 1 66 4 = (7, 269) := by
  decide +kernel

/-- The exact carry at 12073 computed from the two bitmap statistics. -/
def bitmapPsiPilotState : GapPsiState := bitmapPsiBucketNext widePsiPilotState stop origin primeWords 4

/-- The extended certificate uses only one mixture of signed endpoint tests. -/
theorem bitmapPsiPilotVerified : VerifiedGapPsi bitmapPsiPilotState := by
  apply extendVerifiedWidePsi_bucket_of_bounds (by decide +kernel) widePsiPilotVerified
  · exact bitmapPsiBucketNext_sound (by decide +kernel) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) primeWords_correct bucket_is_ordinary widePsiPilotVerified.1
  · decide +kernel

/-- Coverage through 12072. The bucket proof itself reaches every real x < 12073. -/
theorem psiBand_direct_12072 : PsiBand 12072 0.81 := by
  intro x hx top
  have endSite : bitmapPsiPilotState.site = 12073 := by decide +kernel
  exact bitmapPsiPilotVerified.2 x hx (top.trans_lt (by norm_num [endSite]))

end OppermannP2.ButheTransfer
