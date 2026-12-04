import OppermannP2.Analytic.AdaptiveFiniteMoments

/-! Join disjoint, individually certified prime-bitmap slices. -/
namespace OppermannP2.AdaptiveHalfMoments

open Finset AdaptiveFiniteMoments LegendreP2.CompletePrimes

theorem slice_split {lo mid hi : ℕ} (lm : lo ≤ mid) (mh : mid ≤ hi) (cap : hi ≤ limit) :
    sliceMoment lo hi false = sliceMoment lo mid false + sliceMoment mid hi false := by
  rw [sliceMoment_eq cap, sliceMoment_eq (mh.trans cap),sliceMoment_eq cap]
  simp only [sum_filter]
  exact (sum_Ico_consecutive _ lm mh).symm

end OppermannP2.AdaptiveHalfMoments
