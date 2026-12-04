import OppermannP2.HalfJointImplicitInitial

/-! Kernel replay of the full packed start for the first reciprocal-mass
row, including the rough-only digit at its translated address. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open LegendreP2 FiniteSieve Joint.Packed
open FiniteSieve.SimdWords (digit)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem initial_present : (Family.start roughWord).isSome := by decide +kernel

noncomputable def initialState : State := (Family.start roughWord).get initial_present

theorem initial_checked : Family.start roughWord = some initialState :=
  (Option.some_get initial_present).symm

def firstGeometry : Geometry := ⟨22196,by decide,by decide,by decide⟩

theorem first_rough_word : digit roughWord.b firstGeometry.offset = 474804145504 := by
  decide +kernel

theorem initial_sound {n hi : ℕ} (large : 511 ≤ n) (row : InFiniteScore firstGeometry.lo hi n)
    (left : ℕ) (w : ℕ→ℝ) :
    ClampedBoundsOn (4 ∣ ·) Grid.Q n left firstGeometry.top firstGeometry.masterY (-752)
      ((2^15:ℕ).primesBelow) ∅ w 1920 (channels firstGeometry initialState) :=
  signed_seed_sound firstGeometry large row left initial_checked w

#print axioms initial_checked
#print axioms first_rough_word
#print axioms initial_sound

end OppermannP2.HalfJoint.ImplicitJoint
