import OppermannP2.Analytic.D8OrderSupportShape
import OppermannP2.Analytic.AdaptiveD9CompactReplay

/-! Read common ordinary support bounds without changing the order
used for the signed D8 harmonic estimate. -/

namespace OppermannP2.D8EnvelopedProfiles

open AdaptiveD9CompactReplay (coefficient)
open AdaptiveProfileSeeds (ordinary)
open AdaptiveReplay (rows)
open AdaptiveSupport (profileWeight)
open AdaptiveWords (profileValue)
open DeficitSupport (slackPrice slackPrice_nonneg)
open D8OrderSupportShape (envelopeOrders)

set_option Elab.async false

/-- The ordinary replay of the support envelope, independent of the
sieve's signed harmonic calculation. -/
def word (b : Bool) (exactThrough k v : ℕ) (up : Bool) (j : ℕ) : ℕ :=
  AdaptiveProfiles.profile (envelopeOrders b exactThrough) coefficient (ordinary k) v up j

/-- Bound the original support by an ordinary profile of the common
envelope. No harmonic comparison is made between the order choices. -/
theorem sound (b : Bool) (exactThrough k : ℕ) {v : ℕ} (cap : v ≤ 280) (up : Bool) (j : ℕ) :
    profileWeight (fun p => (p:ℝ)⁻¹) (slackPrice 0 k) j
      (rows (AdaptiveD9VariableOrders.Pair.orders b) v up j) ≤
      profileValue (word b exactThrough k v up j) := by
  exact (D8OrderSupportShape.profile_le_envelope b exactThrough cap up j
      (fun p => inv_nonneg.mpr (Nat.cast_nonneg p)) (slackPrice_nonneg 0 k)).trans
    (AdaptiveD9CompactReplay.ordinary_support (envelopeOrders b exactThrough) k cap up j)

#print axioms sound

end OppermannP2.D8EnvelopedProfiles
